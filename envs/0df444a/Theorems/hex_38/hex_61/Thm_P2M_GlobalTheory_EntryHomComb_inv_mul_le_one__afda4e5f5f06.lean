-- Prove2me | Theorems.hex_38.hex_61.Thm_P2M_GlobalTheory_EntryHomComb_inv_mul_le_one__afda4e5f5f06
-- name    : P2M_GlobalTheory_EntryHomComb_inv_mul_le_one__afda4e5f5f06
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:52.05896+00:00
-- url     : https://prove2.me/theorems/38618ae3-e842-55ea-8424-642f1101cadc
-- title:
--   P2 M Global Theory Entry Hom Comb inv mul le one  afda4e5f5f06: P2 M Global Theory Entry Hom Comb inv mul le one  afda4e5f5f06
-- statement:
--   The P2 M Global Theory Entry Hom Comb inv mul le one  afda4e5f5f06 construction uses the P2 M Global Theory Entry Hom Comb inv mul le one  afda4e5f5f06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixUnitIntegralCombEmbeddedHoms.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixUnitIntegralCombEmbeddedHoms.lean#L63-L76

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_24.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixUnitIntegralCombEmbeddedHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
noncomputable section
open GlobalTheory GlobalTheory.EntryHomComb
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_EntryHomComb_inv_mul_le_one__afda4e5f5f06 (D : D7) {lm : Qbar →+* ℂ_[p]} {τ : D.what₂.Tau} (ρ : D.host.E →+* ℂ_[p]) (hρ : tauEmb D lm τ = ρ)
    {N : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {B : Matrix (Fin N) (Fin N) ℂ_[p]}
    {P : Matrix (Fin N) (Fin N) D.host.E}
    (hB : GL3Columns.BasR D lm τ L B) (hP : LocBasisW D ρ L P) (a i : Fin N) : ‖(B⁻¹ * P.map ρ) a i‖ ≤ 1 := by sorry

alias «GlobalTheory».«EntryHomComb».«inv_mul_le_one'» := P2M_GlobalTheory_EntryHomComb_inv_mul_le_one__afda4e5f5f06
