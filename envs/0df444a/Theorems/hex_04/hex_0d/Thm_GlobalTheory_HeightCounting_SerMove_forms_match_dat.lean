-- Prove2me | Theorems.hex_04.hex_0d.Thm_GlobalTheory_HeightCounting_SerMove_forms_match_dat
-- name    : GlobalTheory.HeightCounting.SerMove.forms_match_dat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:45:16.233437+00:00
-- url     : https://prove2.me/theorems/040d6c6d-175e-5d4f-9a8e-d0a37968d5a9
-- title:
--   Ser Move: forms match dat
-- statement:
--   The Ser Move construction uses the forms match dat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedStatesRationalFormsCorrespondCoordinatewis.lean#L94-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedStatesRationalFormsCorrespondCoordinatewis.lean#L94-L113

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_94.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesRationalFormsCorrespondCoordinatewis
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove
set_option maxHeartbeats 4000000

theorem GlobalTheory.HeightCounting.SerMove.forms_match_dat {B B' : Base} {f : Top.Fr B.toPre} {f' : Top.Fr B'.toPre} {T : TwDat B} {T' : TwDat B'} {w : ColW B f T}
    {w' : ColW B' f' T'} {Z : w.Lt} {Z' : w'.Lt} {hX : B.fields.Ok} {hX' : B'.fields.Ok} {Wt : Set B.places.Pl}
    {Wt' : Set B'.places.Pl} (hB : B'.toPre = B.toPre) (z : Dat (w.st Z) w.I hX T Wt) (z' : Dat (w'.st Z') w'.I hX' T' Wt')
    (hN : ExtN z z') (φ : (w.st Z).toD7.what₂.LL →+* (w'.st Z').toD7.what₂.LL)
    (hφ : ∀ t, (w'.st Z').toD7.what₂.embLL (φ t) = (w.st Z).toD7.what₂.embLL t)
    (j : Fin (w.st Z).toD7.R.m) (j' : Fin (w'.st Z').toD7.R.m) (hj : (j : ℕ) = j') :
    z.R.nW j = z'.R.nW j' ∧
    (∀ y : (z.R.FW j).WK, ∃ y' : (z'.R.FW j').WK, ∀ (k : Fin (z.R.nW j))
      (k' : Fin (z'.R.nW j')), (k : ℕ) = k' → y'.1 k' = φ (y.1 k)) ∧
    (∀ y' : (z'.R.FW j').WK, ∃ y : (z.R.FW j).WK, ∀ (k : Fin (z.R.nW j))
      (k' : Fin (z'.R.nW j')), (k : ℕ) = k' → y'.1 k' = φ (y.1 k)) := by sorry
