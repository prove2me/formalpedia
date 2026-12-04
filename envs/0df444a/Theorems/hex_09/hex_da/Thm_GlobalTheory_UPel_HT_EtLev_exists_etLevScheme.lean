-- Prove2me | Theorems.hex_09.hex_da.Thm_GlobalTheory_UPel_HT_EtLev_exists_etLevScheme
-- name    : GlobalTheory.UPel.HT.EtLev.exists_etLevScheme
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:44:04.8355+00:00
-- url     : https://prove2.me/theorems/09da0f3c-8ad4-5809-a347-6f05e019c127
-- title:
--   Et Lev: exists et Lev Scheme
-- statement:
--   The Et Lev construction uses the exists et Lev Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleSchemeRepresentingEtaleLevels.lean#L19-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleSchemeRepresentingEtaleLevels.lean#L19-L56

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_45.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalPointTrivial
import Definitions.hex_d6.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatTorsionSubgroup
import Definitions.hex_90.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupUniversal
import Definitions.hex_05.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleTorsionSubgroupUniversal
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelKernelUniversal
import Definitions.hex_71.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenCondInjectiveGeomStatement
import Definitions.hex_28.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenCondOntoStatement
import Definitions.hex_a1.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSchemeRepresentingEtaleLevels
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev

theorem GlobalTheory.UPel.HT.EtLev.exists_etLevScheme : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (w0 : Ideal (𝓞 D.F)) (r : ℕ), N.Coprime p → IsEtPlace b w0 → ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp R) (o : Obj b N s), ∃ (Y : Scheme.{0}) (π : Y ⟶ S) (lu : D.La → (Over.mk π ⟶ o.A)), IsFinite π ∧ Etale π ∧ IsEtLevOver o w0 r lu ∧ ∀ (T : Over S) (l : D.La → (T ⟶ o.A)), IsEtLevOver o w0 r l → ∃! f : T ⟶ Over.mk π, ∀ y, f ≫ lu y = l y := by sorry
