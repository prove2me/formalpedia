-- Prove2me | solution 1 for GlobalTheory.FinGL.Transport.isIrreducible_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:12:56.704988+00:00
-- url     : https://prove2.me/submissions/4a507979-85ec-46f8-94e8-a15581852984

import Mathlib
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Transport
open Formalism.L2.DIV
namespace GlobalTheory.FinGL.Transport
theorem _root_.solution {G G' V : Type} [Group G] [Group G'] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) (f : G' →* G) (hf : Function.Surjective f) (h : σ.IsIrreducible) :
    Representation.IsIrreducible (σ.comp f : Representation ℂ G' V) := by
  let Φ : Subrepresentation (σ.comp f : Representation ℂ G' V) ≃o Subrepresentation σ :=
    { toFun := fun U => ⟨U.toSubmodule, fun g v hv => by
        obtain ⟨g', rfl⟩ := hf g
        exact U.apply_mem_toSubmodule g' hv⟩
      invFun := fun U => ⟨U.toSubmodule, fun g v hv => U.apply_mem_toSubmodule (f g) hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact Φ.isSimpleOrder
end GlobalTheory.FinGL.Transport
