-- Prove2me | solution 2 for Formalism.MainNotions.BridgeLemma.mem_Uw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:38.346673+00:00
-- url     : https://prove2.me/submissions/33c43903-973b-4306-86df-4609e85bb906

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
theorem solution (p : HeightOneSpectrum (𝓞 F)) (w u : (A p).Ep) :
    u ∈ Uw A δ p w ↔ u ∈ (A p).O ∧ w * algebraMap _ _ (δ p) * u ∈ (A p).O := by 
  exact Iff.rfl
