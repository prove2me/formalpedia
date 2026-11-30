-- Prove2me | Theorems.hex_24.hex_59.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF__VB_pow_inj_22f7579b4b6a
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivF__VB_pow_inj_22f7579b4b6a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:30:46.882316+00:00
-- url     : https://prove2.me/theorems/24598787-6454-5a0f-baa6-812f2077a7b4
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ F  VB pow inj 22f7579b4b6a: P2 M Formalism Main Notions Unused Slot80 Univ F  VB pow inj 22f7579b4b6a
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ F  VB pow inj 22f7579b4b6a construction uses the P2 M Formalism Main Notions Unused Slot80 Univ F  VB pow inj 22f7579b4b6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L360-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L360-L363

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Submodule
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivF__VB_pow_inj_22f7579b4b6a (k : ℕ) :
    Function.Injective ((φVB PD (LL := LL) (V := V)) ^ k : Module.End LL (V ⊗[Qp] B)) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivF».«φVB_pow_inj» := P2M_Formalism_MainNotions_UnusedSlot80_UnivF__VB_pow_inj_22f7579b4b6a
