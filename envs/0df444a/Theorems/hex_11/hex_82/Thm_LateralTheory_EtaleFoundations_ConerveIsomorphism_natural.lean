-- Prove2me | Theorems.hex_11.hex_82.Thm_LateralTheory_EtaleFoundations_ConerveIsomorphism_natural
-- name    : LateralTheory.EtaleFoundations.ConerveIsomorphism.natural
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:19:58.271923+00:00
-- url     : https://prove2.me/theorems/118295d2-50dd-55de-b88c-7a0db8f93c5f
-- title:
--   Conerve Isomorphism: natural
-- statement:
--   The Conerve Isomorphism construction uses the natural property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCechConerveImageIsoCechNerveOfPreservesWidePushouts.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCechConerveImageIsoCechNerveOfPreservesWidePushouts.lean#L46-L58

import Definitions.hex_25.hex_7e.Def_Development_EtaleCohomology_TateTwists_EtaleCechConerveImageIsoCechNerveOfPreservesWide
import Definitions.hex_0a.hex_96.Def_Development_EtaleCohomology_TateTwists_EtaleCechConerveImageIsoCechNerveOfPreservesWidePushouts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ConerveIsomorphism
variable {T : Type 1} [Category.{0} T] [HasFiniteWidePushouts T] (Ψ : T ⥤ PShᵒᵖ)
  {U V : T} (g : U ⟶ V)

theorem LateralTheory.EtaleFoundations.ConerveIsomorphism.natural (a b : ℕ) (σ : Fin (a+1) → Fin (b+1)) :
    (Ψ.map (WidePushout.desc (WidePushout.head (fun _ : Fin (b+1) => g))
      (fun i => WidePushout.ι (fun _ : Fin (b+1) => g) (σ i))
      (fun i => WidePushout.arrow_ι (fun _ : Fin (b+1) => g) (σ i)))).unop ≫ phi Ψ g a =
    phi Ψ g b ≫ WidePullback.lift (WidePullback.base (fun _ : Fin (b+1) => (Ψ.map g).unop))
      (fun i => WidePullback.π (fun _ : Fin (b+1) => (Ψ.map g).unop) (σ i))
      (fun i => WidePullback.π_arrow (fun _ : Fin (b+1) => (Ψ.map g).unop) (σ i)) := by sorry
