-- Prove2me | Theorems.hex_0f.hex_40.Thm_GlobalTheory_SncIso_rsp_ringEquiv
-- name    : GlobalTheory.SncIso.rsp_ringEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:56:25.920466+00:00
-- url     : https://prove2.me/theorems/0f406678-ae15-5ded-89c0-062740e42c05
-- title:
--   Snc Iso: rsp ring Equiv
-- statement:
--   The Snc Iso construction uses the rsp ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncToroidalGenericBoundaryOfSncBoundary.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncToroidalGenericBoundaryOfSncBoundary.lean#L32-L46

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesExist
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncToroidalGenericBoundaryOfSncBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SncIso

theorem GlobalTheory.SncIso.rsp_ringEquiv {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (e : R ≃+* S)
    {n : ℕ} {x : Fin n → R} (h : ReciprocityTheory.AnForm.R.FinalTheorems.Rsp R n x) : ReciprocityTheory.AnForm.R.FinalTheorems.Rsp S n (fun i => e (x i)) := by sorry
