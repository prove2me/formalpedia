-- Prove2me | Theorems.hex_20.hex_75.Thm_P2M_Formalism_L2_S_Pv_Mom_trans__69472c209b8d
-- name    : P2M_Formalism_L2_S_Pv_Mom_trans__69472c209b8d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:27.520995+00:00
-- url     : https://prove2.me/theorems/2075d22a-1a9b-5178-985e-a567937e3790
-- title:
--   P2 M Formalism L2 S Pv Mom trans  69472c209b8d: P2 M Formalism L2 S Pv Mom trans  69472c209b8d
-- statement:
--   The P2 M Formalism L2 S Pv Mom trans  69472c209b8d construction uses the P2 M Formalism L2 S Pv Mom trans  69472c209b8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchurD.lean#L21-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchurD.lean#L21-L59

import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_2a.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_S_Pv_Mom_trans__69472c209b8d (hS : SmoothIrred) {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
    {lam : Fin (2 * r + k + 1) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Mat k r → (H →L[ℂ] H)} {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ}
    {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp]
    {π : Mat k r → (Vp →L[ℂ] Vp)} {μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
    (hlam : Formalism.QuantumDeterminants.IsHCParam lam) (hσ : IsDSHpk k r ε lam σ)
    {w : H} (hw : w ∈ smoothVecs (k := k) (r := r) σ) (hw0 : w ≠ 0)
    (htr : ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), σ x w ∈ smoothVecs (k := k) (r := r) σ)
    {v v' : H} (hv : v ∈ smoothVecs (k := k) (r := r) σ) (hv' : v' ∈ smoothVecs (k := k) (r := r) σ)
    (hI : ∀ v ∈ smoothVecs (k := k) (r := r) σ, ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      Integrable (beInt σ π (psiGen k r z c) v v') (μW.prod μN))
    (hC1 : ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      IsCWCont (k := k) (r := r) σ (fun v => beOp μW μN σ π (psiGen k r z c) v v'))
    (hC2 : ∀ v ∈ smoothVecs (k := k) (r := r) σ,
      IsCWCont (k := k) (r := r) σ (fun v' => beOp μW μN σ π (psiGen k r z c) v v'))
    (hne : beOp μW μN σ π (psiGen k r z c) v v' ≠ 0) :
    ∃ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∃ x₀ ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r),
      beOp μW μN σ π (psiGen k r z c) (σ x w) (σ x₀ w) ≠ 0 := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«trans'» := P2M_Formalism_L2_S_Pv_Mom_trans__69472c209b8d
