-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.Ibc_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:42:36.234631+00:00
-- url     : https://prove2.me/submissions/cec5428d-0953-407a-9893-8457e8e71150

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_2a.hex_27.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_integrand_cont
import Theorems.hex_d2.hex_dc.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_bigCell_contOn
import Theorems.hex_b3.hex_27.Thm_Formalism_QuantumDeterminants_bigCellMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq]
  [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (c : ℂ) {π : Mx k r → (Wp →L[ℂ] Wp)}
    {π' : Mx k r → (Wq →L[ℂ] Wq)} {F : Mx k r → (Wq →L[ℂ] Wp)} (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hsec : IsSection k r z z' μsec) (hπ : ContinuousOn π (UWset k r z))
    (hπ' : ContinuousOn π' (UWset k r z')) (hF : ContinuousOn F (UH (Hpk k r))) :
    ContinuousOn (Ibc z z' c π π' F μsec) (Om z z' ×ˢ S4 z z') := by
  have hg : ContinuousOn (fun p : (Fin r → ℂ) × ℂ => bigCell k r p.1 (μsec p.2)) (Om z z') :=
    bigCell_contOn z z' μsec hsec
  have hmap : ContinuousOn (fun y : ((Fin r → ℂ) × ℂ) × Q4 k r =>
      ((bigCell k r y.1.1 (μsec y.1.2), y.2) : Mx k r × Q4 k r)) (Om z z' ×ˢ S4 z z') :=
    (ContinuousOn.comp (g := fun p : (Fin r → ℂ) × ℂ => bigCell k r p.1 (μsec p.2))
      (f := fun y : ((Fin r → ℂ) × ℂ) × Q4 k r => y.1) hg continuous_fst.continuousOn
      (fun y hy => hy.1)).prodMk continuous_snd.continuousOn
  exact ContinuousOn.comp (g := fun x : Mx k r × Q4 k r => integrand z z' c π π' F x.1 x.2)
    (f := fun y : ((Fin r → ℂ) × ℂ) × Q4 k r => ((bigCell k r y.1.1 (μsec y.1.2), y.2) : Mx k r × Q4 k r))
    (integrand_cont z z' c hπ hπ' hF) hmap
    (fun y hy => ⟨bigCellMem k r y.1.1 (μsec y.1.2) hy.1.1 (hsec.2 y.1.2 hy.1.2).1, hy.2⟩)
end Formalism.MainNotions.LowestKTypeMultiplicity
