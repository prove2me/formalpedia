-- Prove2me | Theorems.hex_35.hex_3c.Thm_GlobalTheory_T_self_dual_lattice_projection_criterion
-- name    : GlobalTheory.T.self_dual_lattice_projection_criterion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:48:21.687532+00:00
-- url     : https://prove2.me/theorems/353cc55c-d020-5091-a1cf-789ffbfe536b
-- title:
--   T: self dual lattice projection criterion
-- statement:
--   The T construction uses the self dual lattice projection criterion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeProjectionCriterionStatement.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeProjectionCriterionStatement.lean#L16-L26

import Mathlib
import Definitions.hex_4c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeProjectionCriterion
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_9d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeProjectionCriterionStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open Formalism.UG (cT)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.self_dual_lattice_projection_criterion : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n m r : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 →
    ∀ L₀ : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L₀ → (∀ v, IsSelfDualAt σ J L₀ v) → (∀ (K : Submodule E (Fin n → E)) (y : Fin n → E), (∀ z ∈ L₀, z ∈ K → hE σ J z y ∈ (algebraMap (𝓞 E) E).range) →
        ∃ z ∈ L₀, ∀ x ∈ K, hE σ J x z = hE σ J x y) →
    ∀ (X Y : Matrix (Fin n) (Fin r) E) (I : Matrix (Fin n) (Fin m) E) (Q : Matrix (Fin m) (Fin n) E),
      cT (σ : E →+* E) X * J * X = 0 → cT (σ : E →+* E) X * J * I = 0 → Q * X = 0 → Q * I = 1 →
      (cT (σ : E →+* E) I * J * I).det ≠ 0 → (cT (σ : E →+* E) I * J * I) * Q = cT (σ : E →+* E) I * J →
      X * (cT (σ : E →+* E) Y * J) + I * Q + Y * (cT (σ : E →+* E) X * J) = 1 →
      ∃ L₀' : Submodule (𝓞 E) (Fin m → E), Submodule.IsLattice E L₀' ∧
        ∀ v, IsSelfDualAt σ (cT (σ : E →+* E) I * J * I) L₀' v := by sorry
