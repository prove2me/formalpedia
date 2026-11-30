-- Prove2me | Theorems.hex_0f.hex_f0.Thm_PositivityTheory_RgUd_Prod_Asm_twHom_comp
-- name    : PositivityTheory.RgUd.Prod.Asm.twHom_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:33:33.070549+00:00
-- url     : https://prove2.me/theorems/0ff03c9c-ba97-50f6-bd87-1ef3dfed1d3e
-- title:
--   Asm: tw Hom comp
-- statement:
--   The Asm construction uses the tw Hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/IsUnitarisableCast.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/IsUnitarisableCast.lean#L24-L29

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
variable {G M V W Z : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

theorem PositivityTheory.RgUd.Prod.Asm.twHom_comp {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G Z} (N : Subgroup G)
    (θ : N →* ℂˣ) (s : M →* G) (hs : ∀ (m : M) (n : N), ∃ h : s m * (n : G) * (s m)⁻¹ ∈ N, θ ⟨_, h⟩ = θ n)
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) (f' : ρ.IntertwiningMap τ) (h : ∀ v, f' v = g (f v))
    (x : TwJacquet ρ N θ) : twHom N θ s hs f' x = twHom N θ s hs g (twHom N θ s hs f x) := by sorry
