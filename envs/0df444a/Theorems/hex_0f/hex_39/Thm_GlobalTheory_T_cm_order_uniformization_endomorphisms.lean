-- Prove2me | Theorems.hex_0f.hex_39.Thm_GlobalTheory_T_cm_order_uniformization_endomorphisms
-- name    : GlobalTheory.T.cm_order_uniformization_endomorphisms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:40:22.248608+00:00
-- url     : https://prove2.me/theorems/0f39e611-bb62-5ced-b52a-e36bffa4cc28
-- title:
--   T: cm order uniformization endomorphisms
-- statement:
--   The T construction uses the cm order uniformization endomorphisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmOrderUniformizationEndomorphismsStatement.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmOrderUniformizationEndomorphismsStatement.lean#L17-L24

import Mathlib
import Definitions.hex_01.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmOrderUniformizationEndomorphisms
import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_41.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmOrderUniformizationEndomorphismsStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_order_uniformization_endomorphisms : GlobalTheory.Published.PeriodComparison → GlobalTheory.Published.AbelianDeRham →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ →
    ∀ (c : Ideal (OF E)), c ≠ ⊥ → ∀ (𝔠 : FracId (FR E)) (L : Set E) (X : Obj (FR E) 𝔠 (Sp ℂ)) (U : Unif φ L 0 X)
      (α : orderC c → (X.A ⟶ X.A)) [∀ a, IsMonHom (α a)],
      (∀ (a : orderC c) w, U.u.ex (fun j ↦ φ (U.e j) (a : E) * w j) = U.u.ex w ≫ α a) →
      Fil X.A = ⨆ i, ⨅ a : orderC c,
        Module.End.eigenspace (push (dp0 ℂ) (𝟙 _) (α a)) (GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations.bar (φ i) a) := by sorry
