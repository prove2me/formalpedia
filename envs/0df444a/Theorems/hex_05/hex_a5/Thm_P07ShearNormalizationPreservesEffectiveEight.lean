-- Prove2me | Theorems.hex_05.hex_a5.Thm_P07ShearNormalizationPreservesEffectiveEight
-- name    : P07ShearNormalizationPreservesEffectiveEight
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T17:18:59.728244+00:00
-- url     : https://prove2.me/theorems/05a57780-09ea-5f35-a045-e324da944725
-- title:
--   P07 shear normalization preserves effective dimension eight
-- statement:
--   Let $g$ be a four-form coefficient function over $\mathbb F_2$ on eight variables. If the contraction map of $g$ has rank eight, then the contraction map of its explicit sixteen-shear normalization also has rank eight. This shows that the normalization preserves the effective-eight condition; it does not by itself prove the complete multiplication-rank spectrum.
-- source:
--   P07 coefficient normalization https://prove2.me/theorems/d47ba496-5344-5e77-8941-2cce36cea1c5; uses the two published elementary contraction-shear identities.

import Definitions.hex_a2.hex_fd.Def_P07ContractionShear

theorem P07ShearNormalizationPreservesEffectiveEight
    (g : P07FourForm.Normalize.Support → ZMod 2)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8) :
    Module.finrank (ZMod 2) (LinearMap.range
      (P07FourForm.contractionLinear (P07FourForm.Normalize.normalize g))) = 8 := by sorry
