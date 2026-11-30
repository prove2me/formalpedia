-- Prove2me | Theorems.hex_14.hex_10.Thm_GlobalTheory_EtaVal_FibEx_core
-- name    : GlobalTheory.EtaVal.FibEx.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:04:36.131317+00:00
-- url     : https://prove2.me/theorems/1410da81-a030-584c-9444-103e9679f950
-- title:
--   Fib Ex: core
-- statement:
--   The Fib Ex construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsFibIntTh.lean#L76-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsFibIntTh.lean#L76-L137

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_8a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsFibIntTh
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.EtaVal.FibEx

theorem GlobalTheory.EtaVal.FibEx.core {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre I D A G) (PP : RigLB G) (hPP : U.LG = PP)
    {T : Over (Spec (CommRingCat.of (FractionRing R)))} [GrpObj T] [IsCommMonObj T] (L' : RigLB T)
    {φ : T.left ⟶ G.left} (cart : IsGrpPullback T G (jK R) φ) (w : LB.Iso L'.L (PP.L.pull φ)) (hw : PGen w)
    (hr : PMaps w (K := PUnit) (fun _ => eSec T) (fun _ => eSec G) (fun _ => 1) L'.rig PP.rig (jK R))
    (θ : LB.Sec PP.L) (σ : LB.Sec L'.L)
    (hθ : ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) j k, φ (r z) ∈ PP.L.U j → r z ∈ L'.L.U k →
      gs (r ≫ φ) z _ (θ.f j) = (Geo.Tor.gw w r z j k).val * gs r z _ (σ.f k)) :
    ∃ (κ : A.A ≅ T) (_ : IsMonHom κ.hom) (_ : κ.hom.left ≫ φ = U.gen.inv.left ≫ pullback.fst G.hom (jK R))
      (w' : LB.Iso A.L (L'.L.pull κ.hom.left)) (ρ : LB.Gen (A.L.pull (eSec A.A))) (w₀ : GlobalTheory.UT.W0 U), PGen w' ∧
      PMaps w' (K := PUnit) (fun _ => eSec A.A) (fun _ => eSec T) (fun _ => 1) ρ L'.rig (𝟙 _) ∧
      GlobalTheory.UT.NormW U w₀ ρ ∧
      ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (th : GlobalTheory.UT.SecA A F 1),
        (∀ (Z : Scheme.{0}) (r : Z ⟶ (TFK (R := R) F ⊗ A.A).left) (z : Z) (JA) (i : L'.L.ι), Good A.L z JA →
          κ.hom.left ((r ≫ (snd (TFK (R := R) F) A.A).left) z) ∈ L'.L.U i →
          gs ((r ≫ (snd (TFK (R := R) F) A.A).left) ≫ κ.hom.left) z _ (σ.f i) =
            (Geo.Tor.gw w' (r ≫ (snd (TFK (R := R) F) A.A).left) z i
              (JA (r ≫ (snd (TFK (R := R) F) A.A).left))).val * GlobalTheory.UT.sA th r z JA) → IntTh U w₀ th := by sorry
