-- Prove2me | Theorems.hex_0c.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell583V2_extra_checked
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell583V2.extra_checked
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T06:34:18.639894+00:00
-- url     : https://prove2.me/theorems/0c73fe95-c17b-5607-9fab-34081b68bef7
-- title:
--   Endpoint certificate extra_checked: EndpointCell583V2FinalV2
-- statement:
--   Original extra_checked statement from HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell583V2FinalV2, retaining the exact fixed rational data and every source hypothesis. The formal statement records the precise computational certificate equality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell583V2FinalV2.lean; Git blob b5ad415122756bae081d36557c67de1c33054422; source SHA-256 9cff02ac697226edabf809358f8e0334dd849b93b01609a09312f7f9af2d42ea; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_06.hex_96.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell583V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell583V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell583V2.extra_checked : extraGuards.all (HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards.check (nodes.map Node.bounds)) = true := by sorry
