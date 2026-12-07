-- Prove2me | Theorems.hex_21.hex_02.Thm_GlobalTheory_ThKKernelLine_hasDerivAt_theta_pure
-- name    : GlobalTheory.ThKKernelLine.hasDerivAt_theta_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:39.511103+00:00
-- url     : https://prove2.me/theorems/2102b578-b6bf-5993-87d9-9071e57bbbae
-- title:
--   Th KKernel Line: has Deriv At theta pure
-- statement:
--   The Th KKernel Line construction uses the has Deriv At theta pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineActionDerivativePureTensor.lean#L31-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineActionDerivativePureTensor.lean#L31-L87

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_15.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsExtra
import Definitions.hex_fc.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineActionDerivativePureTensor
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.ThKKernelLine

theorem GlobalTheory.ThKKernelLine.hasDerivAt_theta_pure (hP : GlobalTheory.FunPr.Hypotheses₂) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (M : Model σ Y W) (ψ : AddChar (AF F) ℂ)
    (χY χW : Chr F E) (om : Rep σ Y W) (hcm : IsCMExt F E σ) (hψ : IsStd ψ) (hM : M.IsGood ψ) (hw : M.IsWeil ψ χY χW om)
    {γ : Multiplicative ℝ →* UA σ W.J} (hγ : γ ∈ Lines σ W) (f f₁ : SInf F (Fin n × Fin d))
    (hD : ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁)
    (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) (hSB : ∀ v, φ v ∈ GlobalTheory.WeilM.SB _)
    (hvac : ∀ᶠ v in Filter.cofinite, φ v = M.vac v) (g : UA σ Y.J) (h : UA σ W.J) :
    HasDerivAt (fun s : ℝ => theta om (pure f φ) g (h * γ (Multiplicative.ofAdd s))) (theta om (pure f₁ φ) g h) 0 := by sorry
