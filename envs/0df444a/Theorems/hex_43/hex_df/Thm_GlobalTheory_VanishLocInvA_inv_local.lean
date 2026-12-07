-- Prove2me | Theorems.hex_43.hex_df.Thm_GlobalTheory_VanishLocInvA_inv_local
-- name    : GlobalTheory.VanishLocInvA.inv_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:12:53.493856+00:00
-- url     : https://prove2.me/theorems/43dfc3de-b62e-5deb-847b-37d329b06da0
-- title:
--   Vanish Loc Inv A: inv local
-- statement:
--   The Vanish Loc Inv A construction uses the inv local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeALocalPartHypothesis.lean#L16-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeALocalPartHypothesis.lean#L16-L62

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationIsoBTriplePair
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartHypothesis
import Theorems.hex_51.hex_a2.Thm_GlobalTheory_VanishLocInv_inv_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.VanishLocInvA
open scoped Classical

theorem GlobalTheory.VanishLocInvA.inv_local : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {b a' : ℕ}
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')),
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, GlobalTheory.ThK.LemF.IsLocPart G.M G₁.M e ei ev →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (u : Matrix (Fin (b + 2)) (Fin (b + 2 + a')) (AE F E)), u ∈ isoA H H' → At (evFin F v) u →
    ∀ φ ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → Fv F v),
      ev v (schr (GlobalTheory.LatVac.psiAt B.ψ v) (GlobalTheory.LatVac.locCo G.M.co v u) φ) = ev v φ := by sorry
