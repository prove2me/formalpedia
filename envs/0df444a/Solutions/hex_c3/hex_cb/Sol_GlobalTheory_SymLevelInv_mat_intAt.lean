-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.mat_intAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:45:37.943228+00:00
-- url     : https://prove2.me/submissions/bf662c09-0cd1-4ea2-b487-4626c6ceb49a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Theorems.hex_ff.hex_09.Thm_GlobalTheory_SymLevelInv_mem_sclLat
import Theorems.hex_e5.hex_fe.Thm_GlobalTheory_SymLevelInv_scE_lt
import Theorems.hex_70.hex_88.Thm_GlobalTheory_SymLevelInv_intAt_ite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q}
namespace GlobalTheory.SymLevelInv
theorem _root_.solution {k₀ rS r t n : ℕ} {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ JGsym P q k₀ rS r t n 0)
    (p p' : ℕ) (hp : p < n) : IntAt P (mat g p p') := by
  have h : eN E (n + 0) p' ∈ lamY P q n 0 fun i => i + 1 := by
    unfold lamY
    rw [mem_sclLat]
    intro l
    rw [scE_lt _ (show l.1 < n from l.2), zpow_zero, inv_one, one_mul]
    exact intAt_ite _
  have h2 := (hg.1 _).2 h
  unfold lamY at h2
  rw [mem_sclLat] at h2
  have h3 := h2 ⟨p, hp⟩
  rw [scE_lt _ hp, zpow_zero, inv_one, one_mul] at h3
  unfold mat atN
  rw [dif_pos (show p < n + 0 from hp)]
  exact h3
end GlobalTheory.SymLevelInv
