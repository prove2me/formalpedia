-- Prove2me | solution 1 for GlobalTheory.RealGal.AttRes.iff_inertiaDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:53:53.273003+00:00
-- url     : https://prove2.me/submissions/f26c9f8d-138c-4add-93de-79cfa1c813cd

import Mathlib
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_bd.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_FinrankAdjoinSqrtNegOne
import Theorems.hex_95.hex_00.Thm_GlobalTheory_RealGal_AttRes_normV_eq_pow
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_Pst_normV_eq_pow
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Af.Bc
open GlobalTheory GlobalTheory.RealGal
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable {L : Type} [Field L] [NumberField L] [Algebra F L]
omit [Algebra F Ω]
namespace GlobalTheory.RealGal
namespace AttRes
theorem _root_.solution [IsTotallyReal F] [Algebra L Ω] {l : ℕ} [Fact l.Prime] {a : ℕ} (π : TR.CuspSub F a)
    (ι : Qbar l ≃+* ℂ) (r : G L Ω →* GL (Fin a) (Qbar l)) :
    AttRes π ι L r ↔ ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, ∃ B, π.HasSat (w.under (𝓞 F)) B ∧
      FrobEig ι r w ((algSat a (normV (w.under (𝓞 F))) B).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun w =>
    ⟨fun h => h _ (AttRes.normV_eq_pow w), fun h f hf => ?_⟩)
  obtain rfl : f = w.asIdeal.inertiaDeg (𝓞 F) :=
    Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm (w.under (𝓞 F)))
      (hf.symm.trans (AttRes.normV_eq_pow w))
  exact h
end AttRes
end GlobalTheory.RealGal
