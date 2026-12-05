-- Prove2me | solution 1 for GlobalTheory.PlaceOrbit.exists_locId_of_completions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:10.104713+00:00
-- url     : https://prove2.me/submissions/b6ea5eec-50f3-4bb0-8c93-864dfd5bf371

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7a.hex_47.Thm_Formalism_MainNotions_Gaps_Loc_exists_spl
import Theorems.hex_56.hex_5c.Thm_GlobalTheory_PlaceOrbit_exists_first_frame
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
namespace GlobalTheory.PlaceOrbit
theorem _root_.solution {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} (L : ColLevel R F E sp gp C A clsLat) {p nV : ℕ} {W Qq : Type}
    [CommRing W] [Field Qq] [Algebra W Qq] (b : E) (hb0 : b ≠ 0) (hb : star b = -b)
    (pl : Fin nV ≃ {v : HeightOneSpectrum (𝓞 F) // ((p : ℕ) : 𝓞 F) ∈ v.asIdeal}) (j : Fin nV → (E →+* Qq))
    (hE : ∀ v, ∃ e : Qq ≃+* (pl v).1.adicCompletion F, (∀ x : F, e (j v (algebraMap F E x)) = algebraMap F _ x) ∧
      ∀ y, y ∈ Set.range (algebraMap W Qq) ↔ e y ∈ (pl v).1.adicCompletionIntegers F) :
    ∃ I : LocId L p nV W Qq, I.pl = pl ∧ ∀ v x, I.iw v x = j v x := by
  choose eQ heQ heW using hE
  have hS : ∀ (w : HeightOneSpectrum (𝓞 F)) (_ : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal),
      ∃ φ : E ⊗[F] w.adicCompletion F ≃+* w.adicCompletion F × w.adicCompletion F,
        (∀ x, φ (sigR sp.cm.sig (w.adicCompletion F) x) = swapR _ (φ x)) ∧
        (∀ a : w.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a)) ∧
        ∀ v, (pl v).1 = w → ∀ x : E, HEq (φ (inclE (F := F) (w.adicCompletion F) x)).1 (eQ v (j v x)) := by
    intro w hw
    obtain ⟨v, hv⟩ := pl.surjective ⟨w, hw⟩
    obtain rfl : (pl v).1 = w := congrArg Subtype.val hv
    obtain ⟨φ, h1, h3, h4⟩ := Formalism.MainNotions.Gaps.Loc.exists_spl sp.cm.sig (fun x => star_star x) sp.cm.deg2 b hb0 hb
      ({ (eQ v).toRingHom.comp (j v) with commutes' := heQ v } : E →ₐ[F] (pl v).1.adicCompletion F)
    refine ⟨φ, h1, h3, fun v' hv' x => ?_⟩
    obtain rfl : v' = v := pl.injective (Subtype.ext hv')
    exact heq_of_eq (h4 x)
  choose spl hs1 hs2 hs3 using hS
  choose fr hfr using fun w hw => exists_first_frame w (spl w hw) (hs2 w hw) L.Lb L.Lb_fin L.Lb_span
  exact ⟨⟨pl, eQ, heW, spl, hs1, hs2, fr, hfr⟩, rfl, fun v x =>
    (eQ v).symm_apply_eq.2 (eq_of_heq (hs3 _ (pl v).2 v rfl x))⟩
end GlobalTheory.PlaceOrbit
