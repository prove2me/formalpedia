-- Prove2me | solution 1 for GlobalTheory.EtC.TrDeg.exists_trace_pullHl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:33.845453+00:00
-- url     : https://prove2.me/submissions/6c8846cd-f308-4956-8cfd-3c6da021fa7d

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCovering
import Definitions.hex_12.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChange
import Definitions.hex_b6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceOfFiniteEtaleDegree
import Theorems.hex_0e.hex_78.Thm_GlobalTheory_EtC_TrDeg_splitBy_of_iso
import Theorems.hex_61.hex_17.Thm_GlobalTheory_EtC_TrDeg_trH_pull
import Theorems.hex_66.hex_5c.Thm_GlobalTheory_EtC_Tr_existsUnique_isTransfer
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_EtC_Tr_redCompat_of_finite_etale
import Theorems.hex_66.hex_9c.Thm_GlobalTheory_EtC_Tr_trHl_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TrDeg
open GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC.TrDeg
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] {Y X : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] [Etale f] (d : ℕ), (∃ (U : Scheme.{0}) (u : U ⟶ X), Etale u ∧ Surjective u ∧ ∃ e : ∐ (fun _ : Fin d => U) ≅ pullback f u, e.hom ≫ pullback.snd f u = Limits.Sigma.desc (fun _ => 𝟙 U)) →
    ∀ n i : ℤ, ∃ tr : Hl l (sch.obj Y) n i →ₗ[ℤ_[l]] Hl l (sch.obj X) n i, ∀ x, tr (pullHl l (sch.map f) n i x) = d • x := by
  rintro l _ Y X f _ _ d ⟨U, u, _, _, e, he⟩ n i
  refine ⟨trHl l f n i, fun x => Subtype.ext (funext fun k => ?_)⟩
  have h := trHl_spec l (redCompat_of_finite_etale l f (fun R _ => existsUnique_isTransfer R f) n i)
  exact (h _ k).trans (trH_pull (ZMod (l ^ k)) f (splitBy_of_iso f u e he) (tw (l ^ k) i) n (x.1 k))
end GlobalTheory.EtC.TrDeg
