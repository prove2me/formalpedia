-- Prove2me | Theorems.hex_46.hex_f9.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_g_mul_val_g_compl
-- name    : DiscreteGroups.sglob.Stick.GSDatum.val_g_mul_val_g_compl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:56:00.748529+00:00
-- url     : https://prove2.me/theorems/46f9ffb1-515d-5728-855f-c1e36d9d3f4c
-- title:
--   GSDatum: val g mul val g compl
-- statement:
--   The GSDatum construction uses the val g mul val g compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L84-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L84-L103

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)

theorem DiscreteGroups.sglob.Stick.GSDatum.val_g_mul_val_g_compl {a : ℕ} (h0 : 0 < a) (ha : a < p ^ f - 1) :
    Q.intValuation (D.g a) * Q.intValuation (D.g (p ^ f - 1 - a)) =
      Q.intValuation (D.ζ - 1) ^ (f * (p - 1)) := by sorry
