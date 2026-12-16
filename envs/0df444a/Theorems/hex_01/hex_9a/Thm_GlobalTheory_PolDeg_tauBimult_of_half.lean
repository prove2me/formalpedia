-- Prove2me | Theorems.hex_01.hex_9a.Thm_GlobalTheory_PolDeg_tauBimult_of_half
-- name    : GlobalTheory.PolDeg.tauBimult_of_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:07:34.250547+00:00
-- url     : https://prove2.me/theorems/019a9104-a484-5305-9b0c-18918c8b953a
-- title:
--   Pol Deg: tau Bimult of half
-- statement:
--   The Pol Deg construction uses the tau Bimult of half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TauBimultOfRefinesPolarisedData.lean#L33-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TauBimultOfRefinesPolarisedData.lean#L33-L97

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoNormalisedRespectsLawsStatement
import Definitions.hex_1a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauBimultOfRefinesPolarisedData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg

theorem GlobalTheory.PolDeg.tauBimult_of_half : ∀ (R : Type) [CommRing R] [IsDomain R] (R' : Type) [CommRing R'] [IsDomain R'] (Q : Data R)
    (ρ : R →+* R') (D : DegPre R') (e : D.X ≃+ Q.X), Function.Injective ρ → Half Q ρ D e (fun _ _ => 1) →
    D.TauBimult := by sorry
