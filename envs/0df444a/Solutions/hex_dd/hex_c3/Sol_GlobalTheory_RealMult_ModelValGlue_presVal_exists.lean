-- Prove2me | solution 1 for GlobalTheory.RealMult.ModelValGlue.presVal_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:19:28.623219+00:00
-- url     : https://prove2.me/submissions/1971404f-c9da-4ba0-99e5-166442d10304

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_49.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObjOfCovers
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNbhdDetGen
import Definitions.hex_f0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsModelVal
import Theorems.hex_b8.hex_31.Thm_GlobalTheory_RealMult_ModelValGlue_existsUnique_smul
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_36.hex_80.Thm_GlobalTheory_RealMult_Obj_IsPullBy_existsUnique_detGen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.ModelValGlue
open GlobalTheory.RealMult.RuleDescend (detCorr_comp isPullBy_comp)
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
namespace GlobalTheory.RealMult.ModelValGlue
theorem _root_.solution {R₀ : Type} [CommRing R₀] (k : ℕ) {A : Type} [CommRing A] {Y : Obj F 𝔠 (Sp A)}
    (δY : Y.DetGen) (h : R₀ ⊗[ℤ] A) {R : Type} [CommRing R] [Algebra R₀ R] {X : Obj F 𝔠 (Sp R)}
    (δ : X.DetGen) {ψ : A →+* R} {χ : X.A.left ⟶ Y.A.left} (hX : X.IsPullBy Y (spMap ψ) χ) :
    ∃ v, IsPresVal k δY h δ ψ χ v := by
  obtain ⟨δ'', -, hu''⟩ := hX.existsUnique_detGen ψ δY
  obtain ⟨u, -, hu'⟩ := existsUnique_smul δ δ''
  refine ⟨u ^ k * tensorEval ψ h, fun δ₃ u₃ h₃ e₃ ↦ ?_⟩
  obtain rfl := hu'' δ₃ h₃
  obtain rfl := hu' u₃ e₃
  rfl
end GlobalTheory.RealMult.ModelValGlue
