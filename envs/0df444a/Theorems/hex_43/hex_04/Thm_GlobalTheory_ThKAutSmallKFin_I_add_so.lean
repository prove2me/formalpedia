-- Prove2me | Theorems.hex_43.hex_04.Thm_GlobalTheory_ThKAutSmallKFin_I_add_so
-- name    : GlobalTheory.ThKAutSmallKFin.I_add_so
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:09:10.890805+00:00
-- url     : https://prove2.me/theorems/43046ce7-e006-5844-bb91-e5e9b1f04587
-- title:
--   Th KAut Small KFin: I add so
-- statement:
--   The Th KAut Small KFin construction uses the I add so property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialThetaKernelFiniteType.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialThetaKernelFiniteType.lean#L39-L49

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOfSkewHermitianTwistStatement
import Definitions.hex_75.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumFiniteDimensionalOrbitStatement
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_ed.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThKAutSmallKFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.ThKAutSmallKFin.I_add_so (hP : GlobalTheory.ThK.KP) (hT : IsTriple B G X om om') {Ψ₁ Ψ₂ : (Fin a' × Fin (a + a') → AF F) → ℂ}
    (h₁ : Ψ₁ ∈ G.M'.So B.ψ B.τ₁) (h₂ : Ψ₂ ∈ G.M'.So B.ψ B.τ₁) :
    G.M'.I om' (Ψ₁ + Ψ₂) = G.M'.I om' Ψ₁ + G.M'.I om' Ψ₂ := by sorry
