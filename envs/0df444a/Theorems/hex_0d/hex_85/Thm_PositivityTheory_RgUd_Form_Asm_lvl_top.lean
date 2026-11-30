-- Prove2me | Theorems.hex_0d.hex_85.Thm_PositivityTheory_RgUd_Form_Asm_lvl_top
-- name    : PositivityTheory.RgUd.Form.Asm.lvl_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:48:32.829892+00:00
-- url     : https://prove2.me/theorems/0d85f331-3c41-50d2-a0e5-eb9711e14d02
-- title:
--   Asm: lvl top
-- statement:
--   The Asm construction uses the lvl top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L190-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L190-L213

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

theorem PositivityTheory.RgUd.Form.Asm.lvl_top (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hh : ∀ v w, B w v = starRingEnd ℂ (B v w))
    (hp : ∀ v, v ≠ 0 → 0 < (B v v).re) (hi : ∀ g v w, B (π g v) (π g w) = B v w)
    (m : ℕ) (hm : m + 1 ≤ N) (hmN : m + 1 = N) : Lvl ψ π m hm B := by sorry
