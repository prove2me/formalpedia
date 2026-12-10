-- Prove2me | Theorems.hex_22.hex_f6.Thm_GlobalTheory_ChowRigid_compare
-- name    : GlobalTheory.ChowRigid.compare
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:11:38.368123+00:00
-- url     : https://prove2.me/theorems/22f686c8-f1a9-5cb5-a738-e23d7fd74542
-- title:
--   Chow Rigid: compare
-- statement:
--   The Chow Rigid construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonHomOverAlgebraicClosure.lean#L46-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonHomOverAlgebraicClosure.lean#L46-L143

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_d3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAV
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointFactorIntegralSubalgebraStatement
import Definitions.hex_ae.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomOverAlgebraicClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_89.Thm_GlobalTheory_FirstSlot_compare
import Theorems.hex_cb.hex_40.Thm_GlobalTheory_LevelTheta_Above_compare
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_SecondPosition_compare
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ChowRigid
open GlobalTheory.Spread

theorem GlobalTheory.ChowRigid.compare (K Ω : Type) [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (S : Type) [CommRing S] [Algebra K S]
    (i : algebraicClosure K Ω →ₐ[K] S) (j : S →ₐ[K] Ω) (ρ : S →ₐ[K] algebraicClosure K Ω)
    (hj : Function.Injective j) (hji : ∀ x, j (i x) = x) (hρi : ∀ x, ρ (i x) = x)
    (A A' : Over (Sp K)) [GrpObj A] [GrpObj A'] (hA : IsAbelianScheme A) (hA' : IsAbelianScheme A')
    (gS : (Over.pullback (spMap (algebraMap K S))).obj A ⟶ (Over.pullback (spMap (algebraMap K S))).obj A')
    [IsMonHom gS]
    (g : (Over.pullback (spMap (algebraMap K (algebraicClosure K Ω)))).obj A ⟶
      (Over.pullback (spMap (algebraMap K (algebraicClosure K Ω)))).obj A')
    [IsMonHom g] (hg : g.left ≫ pullback.fst _ _ = bcMap A.hom ρ ≫ gS.left ≫ pullback.fst _ _) :
    bcMap A.hom (algebraicClosure K Ω).val ≫ g.left ≫ pullback.fst _ _ =
      bcMap A.hom j ≫ gS.left ≫ pullback.fst _ _ := by sorry
