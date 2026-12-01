-- Prove2me | Theorems.hex_14.hex_0d.Thm_ForestQuotaEndpoint_forest_quota_endpoint
-- name    : ForestQuotaEndpoint.forest_quota_endpoint
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:37:00.889137+00:00
-- url     : https://prove2.me/theorems/140d6ce2-7c36-5a34-96dc-266f47b9b9e4
-- title:
--   Maximum induced edges at a forest component quota endpoint
-- statement:
--   For every finite simple undirected forest, let c be the minimum number of its original connected components, ordered by size from largest downward, whose sizes sum to at least k, with c = 0 for k = 0. Among all k-vertex subsets, the maximum number of induced edges is exactly k - c: every such subset induces at most k - c edges, and some k-vertex subset induces exactly k - c edges.
-- source:
--   S03:307

import Definitions.hex_f1.hex_af.Def_T69S03ForestQuota

theorem ForestQuotaEndpoint.forest_quota_endpoint : ForestQuotaEndpoint.ForestQuotaEndpointStatement := by sorry
