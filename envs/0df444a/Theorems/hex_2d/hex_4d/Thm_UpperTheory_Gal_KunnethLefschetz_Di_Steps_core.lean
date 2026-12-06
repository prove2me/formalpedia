-- Prove2me | Theorems.hex_2d.hex_4d.Thm_UpperTheory_Gal_KunnethLefschetz_Di_Steps_core
-- name    : UpperTheory.Gal.KunnethLefschetz.Di.Steps.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:17:05.645746+00:00
-- url     : https://prove2.me/theorems/2d4df368-feb6-54f6-ac70-aa352cdb03eb
-- title:
--   Steps: core
-- statement:
--   The Steps construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/UntwZero.lean#L53-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/UntwZero.lean#L53-L99

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_UntwZero
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di

theorem UpperTheory.Gal.KunnethLefschetz.Di.Steps.core (H : Steps) (hI : In) (hQ : QDiag) (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (hl : (l : k) ≠ 0) (d : ℕ) (hd : 1 ≤ d) {X P W : Scheme.{0}} (p : X ⟶ S k) (p₁ p₂ : P ⟶ X) (Δ : X ⟶ P)
    (hP : IsPullback p₁ p₂ p p) (h₁ : Δ ≫ p₁ = 𝟙 _) (h₂ : Δ ≫ p₂ = 𝟙 _) (hp : SP (d + 1) p) (hpr : IsProj p) (π : W ⟶ P)
    (hπ : IsProper π) (D : CrystallineSemistableComparison.E.LineData W) (hB : Nonempty (Blow (p₁ ≫ p) Δ π D (d + 1)))
    (ζ : ∀ n, Prim (l ^ n) Γ(S k, ⊤)) (x : ∀ n, Ht (l ^ n) (sch.obj W) 2 1) (hx : ∀ n, IsFirstChernClassOfLineBundle (l ^ n) D (x n))
    (v : Hl l (sch.obj W) 2 0)
    (hv : ∀ n, v.1 n = Di.untw (l ^ n) (x n) (rootClass (-1) ((ζ n).map (π ≫ p₁ ≫ p).appTop.hom))) :
    DiagL l d p₁ p₂ π v := by sorry
