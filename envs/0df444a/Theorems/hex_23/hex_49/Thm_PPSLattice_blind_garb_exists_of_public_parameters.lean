-- Prove2me | Theorems.hex_23.hex_49.Thm_PPSLattice_blind_garb_exists_of_public_parameters
-- name    : PPSLattice.blind_garb_exists_of_public_parameters
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:42:55.168634+00:00
-- url     : https://prove2.me/theorems/234921f9-9044-54b5-bfd6-b3bc7624652b
-- title:
--   A public-parameter blind garbler satisfies the mission’s garbling interface
-- statement:
--   Every efficient blind garbler with explicit public size parameters gives an efficient blind garbler in the mission’s unchanged interface. The setup word carries the public parameters. This preserves exact finite-coin sampling and the entire adaptive garbling experiment.
-- source:
--   WW24, Definition 4.1 and Theorem 4.2, https://opencryptology.org/2024/1486/versions/20260428T172000Z.pdf#page=11. Related mission theorem https://prove2.me/theorems/2bc496c7-4311-5ed6-8c51-03f4475517d8.

import Definitions.hex_b3.hex_fa.Def_PPSLattice_PublicGarb
open PPSLattice
set_option autoImplicit false

theorem PPSLattice.blind_garb_exists_of_public_parameters (h : ∃ G : PublicGarb, G.Efficient ∧ G.IsBlind) :
    ∃ G : Garb, G.Efficient ∧ G.IsBlindGarb := by sorry
