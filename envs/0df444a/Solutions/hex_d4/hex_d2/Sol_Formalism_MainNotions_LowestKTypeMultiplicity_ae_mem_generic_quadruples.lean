-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.ae_mem_generic_quadruples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:23:15.738842+00:00
-- url     : https://prove2.me/submissions/634e2af8-bdff-405f-940d-6e53a676ad07

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_cc.hex_b0.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_muN_conc
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (L : LocBessel k r) :
    ∀ᵐ q ∂((L.μW.prod L.μN).prod (L.μW'.prod L.μN)), q ∈ S4 (k := k) (r := r) L.z L.z' := by
  have : SigmaFinite L.μW := L.hμW.1.1
  have : SigmaFinite L.μW' := L.hμW'.1.1
  have : SFinite L.μN := by unfold LocBessel.μN; infer_instance
  have hW : ∀ᵐ x ∂L.μW, Matrix.of x ∈ UWset k r L.z := by rw [ae_iff]; exact L.hμW.1.2.2.1
  have hW' : ∀ᵐ x ∂L.μW', Matrix.of x ∈ UWset k r L.z' := by rw [ae_iff]; exact L.hμW'.1.2.2.1
  have hN : ∀ᵐ x ∂L.μN, Matrix.of x ∈ Nset k r := by rw [ae_iff]; exact muN_conc _
  have h1 : ∀ᵐ p ∂(L.μW.prod L.μN), Matrix.of p.1 ∈ UWset k r L.z ∧ Matrix.of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae hW).and (Measure.quasiMeasurePreserving_snd.ae hN)
  have h2 : ∀ᵐ p ∂(L.μW'.prod L.μN), Matrix.of p.1 ∈ UWset k r L.z' ∧ Matrix.of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae hW').and (Measure.quasiMeasurePreserving_snd.ae hN)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with q a b
  exact ⟨a.1, a.2, b.1, b.2⟩
end Formalism.MainNotions.LowestKTypeMultiplicity
