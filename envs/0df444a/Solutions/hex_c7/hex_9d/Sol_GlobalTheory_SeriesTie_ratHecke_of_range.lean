-- Prove2me | solution 1 for GlobalTheory.SeriesTie.ratHecke_of_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:12.740828+00:00
-- url     : https://prove2.me/submissions/43fbd624-333b-433e-a8e8-34ea9d91ee3f

import Mathlib
import Definitions.hex_2c.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiniteDimensionalSpan
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_cc.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmQAdmissibleConjugatePairPlaces
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.MainNotions.NAdm (TWSet AdmQ)
open GlobalTheory.UnivChar (IsUnivChar withUnivChar)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable {ρ : Setup X} {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : Fin D.R.m} {b : Bool} (rd : Rd ρ Y i j b)
variable {rd}
namespace GlobalTheory.SeriesTie
theorem _root_.solution
    (h1 : ∀ k P, HkIdx i k P → ∀ α R z, ρ.IsHeckeDatum i j b k P α R z → ∀ f, ρ.hecke i j b k P R z (rd f) ∈ Set.range rd)
    (h2 : ∀ k P, HkIdx i k P → ∀ α R z α' R' z', ρ.IsHeckeDatum i j b k P α R z → ρ.IsHeckeDatum i j b k P α' R' z' →
      ∀ f, ρ.hecke i j b k P R z (rd f) = ρ.hecke i j b k P R' z' (rd f)) : RatHecke rd := fun k P hk f => by
  by_cases h : ∃ α R z, ρ.IsHeckeDatum i j b k P α R z
  · obtain ⟨α, R, z, d⟩ := h
    obtain ⟨g, hg⟩ := h1 k P hk α R z d f
    exact ⟨g, fun α' R' z' d' => hg.trans (h2 k P hk α R z α' R' z' d d' f)⟩
  · exact ⟨0, fun α R z d => absurd ⟨α, R, z, d⟩ h⟩
end GlobalTheory.SeriesTie
