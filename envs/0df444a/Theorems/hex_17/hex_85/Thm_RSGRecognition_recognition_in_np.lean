-- Prove2me | Theorems.hex_17.hex_85.Thm_RSGRecognition_recognition_in_np
-- name    : RSGRecognition.recognition_in_np
-- status  : Open
-- author  : @sirawit
-- created : 2026-11-27T18:56:44.138422+00:00
-- url     : https://prove2.me/theorems/17852526-f0f7-5fb1-93d8-115dfaa66d63
-- title:
--   RSG recognition is in $\mathsf{NP}$
-- statement:
--   The language of adjacency-matrix encodings of Riemannian symmetric graphs is in $\mathsf{NP}$.
-- source:
--   RSG project working notes, Recognizing Riemannian symmetric graphs, NP-membership proposition (prop:np).

import Definitions.hex_7d.hex_98.Def_rsg_recognition_core

namespace RSGRecognition

theorem recognition_in_np : InNP rsgLanguage := by sorry

end RSGRecognition
