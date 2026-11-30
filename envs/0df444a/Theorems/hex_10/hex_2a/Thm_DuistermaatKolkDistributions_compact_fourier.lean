-- Prove2me | Theorems.hex_10.hex_2a.Thm_DuistermaatKolkDistributions_compact_fourier
-- name    : DuistermaatKolkDistributions.compact_fourier
-- status  : Open
-- author  : @liuyao
-- created : 2026-11-16T02:10:06.589592+00:00
-- url     : https://prove2.me/theorems/102aa560-900d-4a2d-858a-a03209fe4446
-- title:
--   Fourier transform of compact tests
-- statement:
--   The existing compact Fourier evaluator agrees with tagged box quadrature, is independent of the stored support box, and obeys the Fourier differentiation rule.
-- source:
--   Duistermaat and Kolk, Distributions: Theory and Applications (2010), Chapter 14, pp. 177–220, https://doi.org/10.1007/978-0-8176-4675-2_14. Adapted to the represented Fourier evaluator and its integration contract.

import Definitions.hex_89.hex_a5.Def_liuyao_ca_fd889115_k1_Distributions_FourierMission

theorem DuistermaatKolkDistributions.compact_fourier : ComputableDistributions.CompactFourier.MissionTarget := by sorry
