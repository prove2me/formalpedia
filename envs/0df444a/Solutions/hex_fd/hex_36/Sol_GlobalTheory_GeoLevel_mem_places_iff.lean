-- Prove2me | solution 1 for GlobalTheory.GeoLevel.mem_places_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:07:56.43959+00:00
-- url     : https://prove2.me/submissions/43050b5f-4635-4111-abc0-712635455c06

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFramedPointOfLevelMove
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevActMemMlat
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevMemCuspA
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.L2.Pj Formalism.IndefR.FWT
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.GeoLevel
theorem _root_.solution (hR : R.toLevCh.Is A.μ0) (h : LawsM T.toCore) (hpb : T.pb = R.C.P.pb) (P : Pl D.host.E) :
    P ∈ R.Pg ↔ T.Q.l.Mb ≤ P.asIdeal := by
  rw [hR.Pg, h.half.2, P.isPrime.prod_le, hpb]
  refine exists_congr fun k => ?_
  rw [and_iff_right (Finset.mem_univ k), Ideal.map_le_iff_le_comap]
  constructor
  · intro h
    have h' : P.under (𝓞 D.host.K) = R.C.P.pb k := h
    rw [← h']
    exact le_rfl
  · intro h
    exact HeightOneSpectrum.ext ((R.C.P.pb k).isMaximal.eq_of_le (P.under (𝓞 D.host.K)).isPrime.ne_top h).symm
end GlobalTheory.GeoLevel
