-- Prove2me | Theorems.hex_23.hex_2f.Thm_PositivityTheory_RgUd_Form_Asm_lvl_all
-- name    : PositivityTheory.RgUd.Form.Asm.lvl_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:07.514173+00:00
-- url     : https://prove2.me/theorems/232fbec7-08fe-578b-b205-5ec54b24de0e
-- title:
--   Asm: lvl all
-- statement:
--   The Asm construction uses the lvl all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L264-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L264-L274

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
variable (hψc : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψc hψ1

theorem PositivityTheory.RgUd.Form.Asm.lvl_all (hS : StepForm k) (hsm : IsSmooth π) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hh : ∀ v w, B w v = starRingEnd ℂ (B v w)) (hp : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hi : ∀ g v w, B (π g v) (π g w) = B v w) :
    ∀ d m (hm : m + 1 ≤ N), m + 1 + d = N → ∃ B', Lvl ψ π m hm B' := by sorry
