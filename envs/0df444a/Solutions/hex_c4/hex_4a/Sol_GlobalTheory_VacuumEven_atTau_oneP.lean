-- Prove2me | solution 1 for GlobalTheory.VacuumEven.atTau_oneP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:29:58.62529+00:00
-- url     : https://prove2.me/submissions/0e0f1ebd-8298-474e-8ddf-c36b35dd50fe

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_8a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuumMaximalCompactCharacterRealPlaceStatement
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilled
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_04.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuumMatrixCoefficientEven
import Theorems.hex_ad.hex_32.Thm_GlobalTheory_FockKill_conj_exp
import Theorems.hex_1f.hex_27.Thm_GlobalTheory_Mem_Lift_exp_mem
import Theorems.hex_c8.hex_d3.Thm_GlobalTheory_PointAtPlaceHom_atTau_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacuumEven
namespace GlobalTheory.VacuumEven
theorem _root_.solution {D : D7} {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (τ : D.what₂.Tau)
    {s X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hs : IsCartanInv (gramAt D V τ) s) (hX : X ∈ lieAt V τ)
    (ha : s * X = -(X * s)) (t : ℝ) : atTau θ V τ s * oneP θ V τ X t = oneP θ V τ X (-t) * atTau θ V τ s := by
  obtain ⟨hss, hsU, -⟩ := hs
  unfold oneP
  rw [← GlobalTheory.PointAtPlaceHom.atTau_mul hθ V τ hsU (GlobalTheory.Mem.Lift.exp_mem hX t),
    ← GlobalTheory.PointAtPlaceHom.atTau_mul hθ V τ (GlobalTheory.Mem.Lift.exp_mem hX (-t)) hsU, GlobalTheory.FockKill.conj_exp hss ha t]
end GlobalTheory.VacuumEven
