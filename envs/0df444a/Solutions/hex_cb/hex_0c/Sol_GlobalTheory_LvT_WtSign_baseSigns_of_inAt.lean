-- Prove2me | solution 1 for GlobalTheory.LvT.WtSign.baseSigns_of_inAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:47:49.240586+00:00
-- url     : https://prove2.me/submissions/1339847b-1be9-4808-b468-2a4fde10ed1e

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Theorems.hex_8f.hex_92.Thm_GlobalTheory_LvT_WtSign_signLaw_of_inAt
import Theorems.hex_27.hex_e3.Thm_GlobalTheory_Mem_Base_mem_wts_tops
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
open GlobalTheory.Mem
open GlobalTheory.Mem.Num
theorem solution (B : Base) (C : Formalism.MainNotions.Inhab.FC) (s : Scale) (a b : B.R.A → ℤ) (δ : ℕ → Bool)
    (hb : ∀ t ∈ B.host.TT, 0 ≤ b t)
    (h : ∀ τ : Tau B.R, ∃ h : (inAt C s B.host a b δ (τ : B.R.GG)).OK B.R,
      B.hc τ = (inAt C s B.host a b δ (τ : B.R.GG)).hc B.R h) : BaseSigns B := by
  have h1 := signLaw_of_inAt C s B.host a b δ hb (fun τ : Tau B.R => (τ : B.R.GG)) B.hc h
  exact ⟨fun τ hτ => h1.1 τ ((B.mem_wts_tops τ).1 hτ), h1.2⟩
