-- Prove2me | Theorems.hex_41.hex_40.Thm_GlobalTheory_LeviSec_leviSection_props
-- name    : GlobalTheory.LeviSec.leviSection_props
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:57:07.007157+00:00
-- url     : https://prove2.me/theorems/4140f330-73f4-56dd-ae3f-557818a05c42
-- title:
--   Levi Sec: levi Section props
-- statement:
--   The Levi Sec construction uses the levi Section props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingMultiplicative.lean#L34-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingMultiplicative.lean#L34-L178

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_19.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementHermitianStatement
import Definitions.hex_9c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementFormRestrictStatement
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementNondegenerateStatement
import Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicDecompContinuousStatement
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerClosedStatement
import Definitions.hex_0a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIffStatement
import Definitions.hex_6d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviSec

theorem GlobalTheory.LeviSec.leviSection_props : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n n₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (r s r₁ s₁ i₀ i₁ : ℕ) (H : Plane E n n₁), B.IsGood σ → X.IsHerm σ B r s →
    X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ m : (AE F E)ˣ → UA σ X₁.J → UA σ X.J, (∀ l g₀, IsLevi H l g₀ (m l g₀)) →
    (∀ l l' g g', m (l * l') (g * g') = m l g * m l' g') ∧ Continuous (fun x : (AE F E)ˣ × UA σ X₁.J => m x.1 x.2) ∧
    (∀ l g, m l g ∈ GlobalTheory.IwLine.lineStab σ X.J H.x) ∧
    (∀ q ∈ GlobalTheory.IwLine.lineStab σ X.J H.x, ∃! z : unip σ X H × ((AE F E)ˣ × UA σ X₁.J), q = z.1.1 * m z.2.1 z.2.2) ∧
    IsClosed (GlobalTheory.IwLine.lineStab σ X.J H.x : Set (UA σ X.J)) ∧ IsClosed (unip σ X H : Set (UA σ X.J)) ∧
    unip σ X H ≤ GlobalTheory.IwLine.lineStab σ X.J H.x ∧ ∀ q ∈ GlobalTheory.IwLine.lineStab σ X.J H.x, ∀ u ∈ unip σ X H, q * u * q⁻¹ ∈ unip σ X H := by sorry
