-- Prove2me | Theorems.hex_26.hex_d5.Thm_RSGRecognition_subgroup_criterion
-- name    : RSGRecognition.subgroup_criterion
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-27T18:24:15.266323+00:00
-- url     : https://prove2.me/theorems/26d57402-5a07-5767-b6e4-40d1d623d8df
-- title:
--   Stabilizer-center criterion for Riemannian systems
-- statement:
--   For a finite simple graph, a Riemannian system exists if and only if one subgroup of the graph automorphism group has an admissible central involution in each vertex and edge stabilizer.
-- source:
--   RSG project working notes, Recognizing Riemannian symmetric graphs, subgroup criterion (thm:subgroup).

import Definitions.hex_7d.hex_98.Def_rsg_recognition_core

namespace RSGRecognition

theorem subgroup_criterion {V : Type} [Finite V] (G : SimpleGraph V) :
    IsRSG G ↔ HasCentralWitnesses G := by sorry

end RSGRecognition
