-- Prove2me | Theorems.hex_23.hex_75.Thm_PositivityTheory_SiegelWeilFormula_Krd_conjT_frame
-- name    : PositivityTheory.SiegelWeilFormula.Krd.conjT_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:35.237664+00:00
-- url     : https://prove2.me/theorems/23750af0-6ebc-537c-8daa-6372bf46d4a0
-- title:
--   Krd: conj T frame
-- statement:
--   The Krd construction uses the conj T frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/FrameOfSig.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/FrameOfSig.lean#L15-L24

import Definitions.hex_ce.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RdExOf
import Definitions.hex_82.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_FrameOfSig
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem PositivityTheory.SiegelWeilFormula.Krd.conjT_frame {n : ℕ} (c : E) (J : Matrix (Fin n) (Fin n) E) (hJ : ∀ i j, σ (J j i) = c * J i j)
    (hss : ∀ x, σ (σ x) = x) (b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :
    ((b.transpose * dbl J * b.map σ).map σ).transpose = c • (b.transpose * dbl J * b.map σ) := by sorry
