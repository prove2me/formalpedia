-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.iterHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:16:58.87637+00:00
-- url     : https://prove2.me/submissions/483af84b-bb8a-4189-8a76-1534959e585e

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_0f.hex_f0.Thm_PositivityTheory_RgUd_Prod_Asm_twHom_comp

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) : ∀ (j : ℕ) {n : ℕ} {τ τ' τ'' : MRep k (n + j)}
    (f : τ.ρ.IntertwiningMap τ'.ρ) (g : τ'.ρ.IntertwiningMap τ''.ρ) (f' : τ.ρ.IntertwiningMap τ''.ρ),
    (∀ v, f' v = g (f v)) → ∀ x, iterHom ψ j f' x = iterHom ψ j g (iterHom ψ j f x)
  | 0, _, _, _, _, _, _, _, h, x => h x
  | j + 1, _, _, _, _, f, g, f', h, x =>
    solution ψ j (phiHom ψ f) (phiHom ψ g) (phiHom ψ f') (twHom_comp _ _ _ _ f g f' h) x
end PositivityTheory.RgUd.Prod.Asm
