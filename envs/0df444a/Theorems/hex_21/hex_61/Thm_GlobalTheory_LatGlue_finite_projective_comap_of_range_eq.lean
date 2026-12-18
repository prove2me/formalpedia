-- Prove2me | Theorems.hex_21.hex_61.Thm_GlobalTheory_LatGlue_finite_projective_comap_of_range_eq
-- name    : GlobalTheory.LatGlue.finite_projective_comap_of_range_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:41:57.533137+00:00
-- url     : https://prove2.me/theorems/21615621-47c9-53df-b695-02bac091d1ee
-- title:
--   Lat Glue: finite projective comap of range eq
-- statement:
--   The Lat Glue construction uses the finite projective comap of range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendedLatticeFiniteProjective.lean#L13-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendedLatticeFiniteProjective.lean#L13-L38

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticeFiniteProjective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
set_option autoImplicit false
open GlobalTheory GlobalTheory.LatGlue

theorem GlobalTheory.LatGlue.finite_projective_comap_of_range_eq {A B : Type} [CommRing A] [CommRing B] (γ : A →+* B)
    (hγ : Function.Injective γ) (R : Subring B) (hR : γ.range = R) {ι : Type} (L : Submodule B (ι → B))
    (M : Submodule R (ι → R)) (hM : ∀ a : ι → R, a ∈ M ↔ (fun i => (a i : B)) ∈ L)
    [Module.Finite R M] [Module.Projective R M] :
    Module.Finite A (L.comap (piMap γ ι)) ∧ Module.Projective A (L.comap (piMap γ ι)) := by sorry
