-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue.eq_fpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:51:00.651615+00:00
-- url     : https://prove2.me/submissions/71e32519-9fa7-40ed-bd79-ad16022262d0

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_6d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectorsStatement
import Definitions.hex_82.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectorsStatement
import Definitions.hex_3f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRingStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
import Theorems.hex_ae.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_fpt_under
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_fpt_snd
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] (z : Formalism.L2.Pj.FrPt Xo c S) {F : Type} [Field F]
    (ψ : S →+* F) {y : Sp F ⟶ Xo.XF c} (h1 : under y = spMap ψ ≫ z.x)
    (h2 : y ≫ pullback.snd _ _ = spMap (ψ.comp (algebraMap c.F S))) : y = fpt z ψ :=
  pullback.hom_ext (h1.trans (fpt_under z ψ).symm) (h2.trans (fpt_snd z ψ).symm)
end GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
