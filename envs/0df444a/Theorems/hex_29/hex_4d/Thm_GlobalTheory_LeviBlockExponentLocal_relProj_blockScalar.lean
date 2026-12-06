-- Prove2me | Theorems.hex_29.hex_4d.Thm_GlobalTheory_LeviBlockExponentLocal_relProj_blockScalar
-- name    : GlobalTheory.LeviBlockExponentLocal.relProj_blockScalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:39:11.788005+00:00
-- url     : https://prove2.me/theorems/294da4ee-e8d8-57e9-b04e-891d8d5b06f8
-- title:
--   Levi Block Exponent Local: rel Proj block Scalar
-- statement:
--   The Levi Block Exponent Local construction uses the rel Proj block Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L35-L47

import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Theorems.hex_4c.hex_aa.Thm_GlobalTheory_LeviBlockExponentLocal_blockScalar_mem_relParab
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.LeviBlockExponentLocal GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LeviBlockExponentLocal.relProj_blockScalar (N i : ℕ) (ϖ : kˣ) {β : Type} {c : Fin (i + 2) → β → Type} [LinearOrder β] [Fintype β]
    [∀ j r, Fintype (c j r)] [∀ j r, DecidableEq (c j r)]
    (g : ∀ j, (Σ r, c j r) ≃ Fin (blockSizes₂ N i j)) (j : Fin (i + 2)) (r : β) :
    relProj k g ⟨blockScalar₂ k N i ϖ, blockScalar_mem_relParab N i ϖ g⟩ j r =
      Matrix.GeneralLinearGroup.scalar _ (if j = ⟨i, by omega⟩ then ϖ else 1) := by sorry
