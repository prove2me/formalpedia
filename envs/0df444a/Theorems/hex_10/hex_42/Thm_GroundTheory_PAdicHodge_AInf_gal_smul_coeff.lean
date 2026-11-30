-- Prove2me | Theorems.hex_10.hex_42.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_coeff
-- name    : GroundTheory.PAdicHodge.AInf.gal_smul_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:40:12.499802+00:00
-- url     : https://prove2.me/theorems/1042186e-d846-4926-9a8b-a680bfde319a
-- title:
--   AInf: gal smul coeff
-- statement:
--   The AInf construction uses the gal smul coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AInfGalois.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AInfGalois.lean#L137-L139

import Mathlib
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Definitions.hex_0b.hex_79.Def_GroundTheory_PAdicHodge_AInfTopology
import Definitions.hex_90.hex_66.Def_GroundTheory_PAdicHodge_TiltMap
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.AInf
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.AInf.gal_smul_coeff (σ : Gal(PadicAlgCl p/K)) (x : AInf ℂ_[p] p) (n : ℕ) :
    (σ • x).coeff n = preTiltMap p (galCp σ : ℂ_[p] →+* ℂ_[p]) (norm_galCp_toRingHom σ) (x.coeff n) := by sorry
