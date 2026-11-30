-- Prove2me | Theorems.hex_2e.hex_8c.Thm_LateralTheory_EtaleFoundations_TensUnivDeg_alpha_locSurj
-- name    : LateralTheory.EtaleFoundations.TensUnivDeg.alpha_locSurj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:28.956314+00:00
-- url     : https://prove2.me/theorems/2e8c0baa-497b-5c82-9980-7a907253f285
-- title:
--   Tens Univ Deg: alpha loc Surj
-- statement:
--   The Tens Univ Deg construction uses the alpha loc Surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingDegreewiseUniversalOfSheafific.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingDegreewiseUniversalOfSheafific.lean#L90-L96

import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
import Definitions.hex_4a.hex_fd.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingDegreewiseUniversalOfSheafific
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensUnivDeg
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.TensUnivDeg.alpha_locSurj {I J K : Cx R} (τ : Pair I J K) (hτ : τ.IsTensor) (w : ℤ) :
    Presheaf.IsLocallySurjective Scheme.etaleTopology (alpha τ w) := by sorry
