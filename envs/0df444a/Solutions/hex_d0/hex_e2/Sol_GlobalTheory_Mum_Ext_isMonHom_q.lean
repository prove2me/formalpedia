-- Prove2me | solution 1 for GlobalTheory.Mum.Ext.isMonHom_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:49:29.961399+00:00
-- url     : https://prove2.me/submissions/b58d3004-a777-40b3-ad32-2a13b13cfe5d

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_23.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionPullbackThetaValue
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRayQuotient
import Definitions.hex_01.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionSmoothAffineSurjectiveFourierTerms
import Theorems.hex_aa.hex_c6.Thm_P2M_GlobalTheory_Mum_Ext___b_3624968af7bf
import Theorems.hex_67.hex_8a.Thm_GlobalTheory_TorusModel_isAdd_iff
import Theorems.hex_e7.hex_6a.Thm_GlobalTheory_ZJ_KerSubgroup_isMonHom_of_mul
import Theorems.hex_a1.hex_4e.Thm_P2M_GlobalTheory_RayEv_Ray___b_1d691a980158
import Theorems.hex_b7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isAdd_iff
import Theorems.hex_bf.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isMonHom_of_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Ext
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht GlobalTheory.TorusModel GlobalTheory.TorusExt GlobalTheory.Serre GlobalTheory.RayEv Formalism.L2.Pj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} (Y : Ext D)
namespace GlobalTheory.Mum.Ext
theorem _root_.solution : IsMonHom Y.q :=
  isMonHom_of_mul _ fun T x x' => by
    rw [← Φ_b, ← Φ_b, ← Φ_b]; exact ((TorusModel.isAdd_iff _ _ _).1 (Y.rep.2 T x x')).1
end GlobalTheory.Mum.Ext
