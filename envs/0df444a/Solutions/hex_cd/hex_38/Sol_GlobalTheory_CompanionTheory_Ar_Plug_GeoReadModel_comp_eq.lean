-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.GeoReadModel.comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:30:09.748487+00:00
-- url     : https://prove2.me/submissions/aa96ed09-ad30-4063-b333-4a66a106bd72

import Mathlib
import Definitions.hex_71.hex_bf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoRead
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_e8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompEmbEqOfFrBor
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FrBorDiagUnique
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_da.hex_18.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoReadOfGeo
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_00.hex_45.Thm_GlobalTheory_Frames_frBor_calculus
import Theorems.hex_da.hex_d1.Thm_GlobalTheory_Reg_GenericFlagInj_eq_of_frBor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.GeoReadModel
open CategoryTheory NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar.Rec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx} {Fr : Small.GenFrame Or} {h : GenFrEx Xo c} {Z : Comp Xo c}
namespace GlobalTheory.CompanionTheory.Ar.Plug.GeoReadModel
theorem _root_.solution {Z' : Comp Xo c} {R : Reading Fr h Z} {R' : Reading Fr h Z'} (g : GeoRead R) (g' : GeoRead R') :
    Z = Z' ∧ HEq R.φ R'.φ := by
  letI := Small.cstAlg Or
  obtain ⟨y, hm, hb⟩ := g
  obtain ⟨y', hm', hb'⟩ := g'
  have hi := (GlobalTheory.Frames.frBor_calculus E H Dw l Xo c RM.Ω y' Fr.y₀ y').2.2.2 _ hb'
  have hc := (GlobalTheory.Frames.frBor_calculus E H Dw l Xo c RM.Ω y Fr.y₀ y').2.2.1 _ _ hb hi
  obtain ⟨rfl, he⟩ := GlobalTheory.Reg.GenericFlagInj.eq_of_frBor h Z Z' _ _ y y' _ hm hm' hc
  exact ⟨rfl, heq_of_eq (congrArg AlgHom.toRingHom (eq_of_heq he))⟩
end GlobalTheory.CompanionTheory.Ar.Plug.GeoReadModel
