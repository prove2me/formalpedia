-- Prove2me | Theorems.hex_01.hex_6a.Thm_MarkovScattering_ParticleRootMass_Classification_four_blocks_iff
-- name    : MarkovScattering.ParticleRootMass.Classification.four_blocks_iff
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:28:30.501161+00:00
-- url     : https://prove2.me/theorems/016a1f9b-874a-5b4e-ba28-1b3709a6e827
-- title:
--   Four family blocks classify the charge- and colour-equivariant D5 rest operator
-- statement:
--   Consider the model's eight weak-doublet ports in one matter orientation. A forward, momentum-independent, spin-scalar rest operator is represented by a complex three-family matrix for each ordered pair of ports. It commutes with the model's electric and two diagonal colour markings and is invariant under simultaneous colour transpositions of the ports if and only if it is diagonal in the port index and given by a unique family matrix for each channel: up, down, charged lepton, and neutral lepton. The four complex matrices are arbitrary under these conditions.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleRootMassClassification.lean#L84-L104

import Definitions.hex_78.hex_02.Def_MarkovScattering_D5RestClassification

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
open MarkovScattering.ParticleD5 MarkovScattering.ParticleRootMass MarkovScattering.ParticleRootMass.Classification Matrix
noncomputable section

theorem MarkovScattering.ParticleRootMass.Classification.four_blocks_iff (A : Block) :
    chargesConserved A ∧ colourCovariant A ↔ ∃! F : Channel → Mix, A = fourBlocks F := by sorry
