-- Prove2me | Theorems.hex_2b.hex_e1.Thm_GlobalTheory_ShFam_Mumford_src
-- name    : GlobalTheory.ShFam.Mumford.src
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:09:03.702563+00:00
-- url     : https://prove2.me/theorems/2be1eba0-cbce-5aa8-b90b-c132d7538b3d
-- title:
--   Mumford: src
-- statement:
--   The Mumford construction uses the src property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordUShimOf.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordUShimOf.lean#L21-L31

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Mumford
open Classical

theorem GlobalTheory.ShFam.Mumford.src (h : GlobalTheory.Published.MumfordProportionality) {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
    (s : FinalTheorems S κ) (L : CmList A) (Φ : s.Flag) (k : s.Comp) (la : D.what₂.Tau → Fin N → ℤ) :
    (((Φ.C k).Y.inter (fun _ => s.Lw L Φ k la) : ℤ) : ℝ) =
      GlobalTheory.TrueCx.covol ((s.U κ.σ₀).X k) * Formalism.DegreeFormula.flagDeg D.what₂.Tau N (fun τ i => (la τ i : ℝ)) := by sorry
