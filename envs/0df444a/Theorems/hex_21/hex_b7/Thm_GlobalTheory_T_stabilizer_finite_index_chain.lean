-- Prove2me | Theorems.hex_21.hex_b7.Thm_GlobalTheory_T_stabilizer_finite_index_chain
-- name    : GlobalTheory.T.stabilizer_finite_index_chain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T03:15:47.34456+00:00
-- url     : https://prove2.me/theorems/21b711a6-5473-5f64-8345-c74c301417ed
-- title:
--   T: stabilizer finite index chain
-- statement:
--   The T construction uses the stabilizer finite index chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerFiniteIndexChainStatement.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerFiniteIndexChainStatement.lean#L11-L21

import Mathlib
import Definitions.hex_ea.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFiniteIndexChain
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_f2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFiniteIndexChainStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stabilizer_finite_index_chain : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (n n₁ : ℕ) (V : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n) (V₁ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n₁)
    (r s i₀ i₁ : ℕ) (H : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Plane E n n₁), B.IsGood σ → V.IsHerm σ B r s → H.IsAdapted σ B V V₁ i₀ i₁ →
    ∀ K : Subgroup (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ V.J), GlobalTheory.ThK.IsStab (X := V) B K →
      ∃ (m : ℕ) (X Y : Matrix (Fin n) (Fin (m + 1)) E) (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E))
        (c : GAd σ ((1 : E) • V.J.map σ)),
        IsWittFrame σ ((1 : E) • V.J.map σ) X Y ∧ GlobalTheory.EisLine.IsAdapted σ ((1 : E) • V.J.map σ) X Y L a ∧
        col0 X = Matrix.of (fun i (_ : Fin 1) => H.x i) ∧
        ∀ g : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ V.J, g ∈ K ↔ ∃ k ∈ levelAll σ ((1 : E) • V.J.map σ) L a,
          (g : GL (Fin n) (AF F ⊗[F] E)) = matHom _ σ _ c * matHom _ σ _ k * (matHom _ σ _ c)⁻¹ := by sorry
