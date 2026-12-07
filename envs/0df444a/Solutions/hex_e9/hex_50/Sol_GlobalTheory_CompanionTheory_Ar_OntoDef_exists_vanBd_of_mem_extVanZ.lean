-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OntoDef.exists_vanBd_of_mem_extVanZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:41.64747+00:00
-- url     : https://prove2.me/submissions/23c2cb50-81dd-419f-a9f9-0d51dec6bb8d

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Theorems.hex_fc.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_pull_inc__mem_vanBd_68e5211a8f6b
import Theorems.hex_6f.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_sec__ruleTop_ebdd555fabca
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OntoDef
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.CompHS
open GlobalTheory.AllWt (secZ exOf)
open GlobalTheory.FlagMod (FlagCover)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y)
variable {X} {e : Ix Dw → ℤ}
namespace GlobalTheory.CompanionTheory.Ar.OntoDef
theorem _root_.solution {la : AllWt.Weight Dw} {f : secZ Xo c (exOf Dw la 0)}
    (hf : f.1 ∈ extVanZ X (exOf Dw la 0)) (Z : Comp Xo c) :
    ∃ s ∈ vanBd X Z la, restr le_top s = sec₀ X Z _ f := by
  obtain ⟨f, hf'⟩ := f
  obtain ⟨s, hs, rfl⟩ := hf
  exact ⟨_, pull_inc₀_mem_vanBd hs Z, (sec₀_ruleTop s Z).symm⟩
end GlobalTheory.CompanionTheory.Ar.OntoDef
