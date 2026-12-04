-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.lintegral_four_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:46:22.824473+00:00
-- url     : https://prove2.me/submissions/91cd5515-a1e6-4192-92d5-a7ecd4dc32ec

import Mathlib
import Definitions.hex_ec.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MemOmLoc
import Definitions.hex_fa.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralThreeComap
import Theorems.hex_b0.hex_98.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_comap_lint
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.L2.SG.RealObj.EnergyIntOm Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (C : Choice X θ) (τ : D.what₂.Tau) {ν0 ν0' μ1 μ1' : Measure (Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)}
    (h0 : ν0 {m | Matrix.of m ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0)
    (h0' : ν0' {m | Matrix.of m ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0)
    (h1 : μ1 {m | Matrix.of m ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0)
    (h1' : μ1' {m | Matrix.of m ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0)
    (G : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS →
      Formalism.QuantumDeterminants.Mt D.R.k D.R.rS → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ x', ∫⁻ s, ∫⁻ s', G (Tm C τ x) (Tm C τ x') (Tm C τ s) (Tm C τ s')
      ∂(μ1'.comap (Tm C τ)) ∂(μ1.comap (Tm C τ)) ∂(ν0'.comap (Tm C τ)) ∂(ν0.comap (Tm C τ)) =
    ∫⁻ m, ∫⁻ m', ∫⁻ p, ∫⁻ p', G m m' p p' ∂μ1' ∂μ1 ∂ν0' ∂ν0 := by
  rw [← comap_lint C τ h0 (fun m => ∫⁻ m', ∫⁻ p, ∫⁻ p', G m m' p p' ∂μ1' ∂μ1 ∂ν0')]
  refine lintegral_congr fun x => ?_
  rw [← comap_lint C τ h0' (fun m' => ∫⁻ p, ∫⁻ p', G (Tm C τ x) m' p p' ∂μ1' ∂μ1)]
  refine lintegral_congr fun x' => ?_
  rw [← comap_lint C τ h1 (fun p => ∫⁻ p', G (Tm C τ x) (Tm C τ x') p p' ∂μ1')]
  refine lintegral_congr fun s => ?_
  rw [← comap_lint C τ h1' (fun p' => G (Tm C τ x) (Tm C τ x') (Tm C τ s) p')]
end Formalism.L2.SG.RealObj.EnergyConvJ
