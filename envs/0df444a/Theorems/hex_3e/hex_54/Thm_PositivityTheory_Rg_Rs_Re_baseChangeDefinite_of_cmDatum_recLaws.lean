-- Prove2me | Theorems.hex_3e.hex_54.Thm_PositivityTheory_Rg_Rs_Re_baseChangeDefinite_of_cmDatum_recLaws
-- name    : PositivityTheory.Rg.Rs.Re.baseChangeDefinite_of_cmDatum_recLaws
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T20:42:26.422423+00:00
-- url     : https://prove2.me/theorems/3e548a00-ec68-5363-b42f-aebb4480b779
-- title:
--   Re: base Change Definite of cm Datum rec Laws
-- statement:
--   The Re construction uses the base Change Definite of cm Datum rec Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/DiscreteSpectrumUnitarity/BaseChangeDefiniteOfCmDatumRecLaws.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/DiscreteSpectrumUnitarity/BaseChangeDefiniteOfCmDatumRecLaws.lean#L107-L112

import Definitions.hex_54.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BcSpeh
import Definitions.hex_e0.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfHyp
import Definitions.hex_72.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BaseChangeDefiniteOfCmDatumRecLaws
import Theorems.hex_b6.hex_0e.Thm_GlobalTheory_DefiniteBCFrozen_baseChangeDefinite_of_cmDatum_recLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.Re
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
attribute [local instance] host_isCMField
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions

theorem PositivityTheory.Rg.Rs.Re.baseChangeDefinite_of_cmDatum_recLaws : ∀ (D : D7) (rc : RecMap D.naut), GlobalTheory.Published.BaseChangeDefiniteUnitary →
    GlobalTheory.Published.BernsteinUnitaryProductIrreducible → DiscreteSpectrumReg D.host.E → RecProd rc → RecSpeh rc →
    RecSatake rc → CuspRead rc → UnitaryRead D.nbc rc → SphericalInertData.Conclusion1 D := by sorry
