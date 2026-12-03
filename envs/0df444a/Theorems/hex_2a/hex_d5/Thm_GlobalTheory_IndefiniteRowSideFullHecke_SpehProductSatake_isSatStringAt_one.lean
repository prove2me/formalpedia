-- Prove2me | Theorems.hex_2a.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SpehProductSatake_isSatStringAt_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake.isSatStringAt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:46.895168+00:00
-- url     : https://prove2.me/theorems/2ad500ad-0e0e-5bc0-a5ed-d4a0e48c3364
-- title:
--   Speh Product Satake: is Sat String At one
-- statement:
--   The Speh Product Satake construction uses the is Sat String At one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SpehProductSatake.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SpehProductSatake.lean#L84-L88

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SpehProductSatake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n c : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake.isSatStringAt_one (π : Submodule ℂ (UA E 1 → ℂ)) (w : HeightOneSpectrum (𝓞 E)) :
    IsSatStringAt π (a := fun _ : Fin 1 => 1) (fun _ => CG.ofChar 1) (fun _ => 1) w := by sorry
