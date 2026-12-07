-- Prove2me | Theorems.hex_48.hex_22.Thm_Kyprianou_Ch10_LampertiRepair_avram_negative_triplet_exponent_eq_chapter_eight
-- name    : Kyprianou.Ch10.LampertiRepair.avram_negative_triplet_exponent_eq_chapter_eight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:43:36.807088+00:00
-- url     : https://prove2.me/theorems/48225b3a-4248-5ed6-bbce-7dd4100aad88
-- title:
--   The reflected real exponents agree in the Chapter 8 and Avram conventions
-- statement:
--   The drift sign, truncation convention and supported jump integral agree after reflection.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.avram_negative_triplet_exponent_eq_chapter_eight (d σ β : ℝ)
    (ν : Measure ℝ) (hν : ν (Ici 0) = 0) :
    AvramDividend.Classical.laplaceExponent (-d) σ ν β =
      Kyprianou.Ch08.tripletLaplace d σ ν β := by sorry
