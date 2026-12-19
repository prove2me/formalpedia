-- Prove2me | Theorems.hex_33.hex_59.Thm_P2M_CrystallineSemistableComparison_GlueP__xlaws_661d6c0640f9
-- name    : P2M_CrystallineSemistableComparison_GlueP__xlaws_661d6c0640f9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:32:47.893503+00:00
-- url     : https://prove2.me/theorems/3359a7db-53b3-5ba4-a32e-26c0609c74b5
-- title:
--   P2 M Crystalline Semistable Comparison Glue P  xlaws 661d6c0640f9: P2 M Crystalline Semistable Comparison Glue P  xlaws 661d6c0640f9
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue P  xlaws 661d6c0640f9 construction uses the P2 M Crystalline Semistable Comparison Glue P  xlaws 661d6c0640f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/LimOneExAlt.lean#L53-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/LimOneExAlt.lean#L53-L69

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtMapP
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
import Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
import Definitions.hex_9f.hex_be.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernCompatGlue
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_EtaleMapFirstChern
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_df.hex_8a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneExAlt
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueP'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (Amp : ∀ M : Model l K, E.LineData M.X → Prop)
variable (r : Res l K) (ζ : E.Roots l) (μ : r.Cup)

theorem P2M_CrystallineSemistableComparison_GlueP__xlaws_661d6c0640f9 (hR : E.RIn l) (hU : E.FirstChernUniqueEtale) (hCH : B.CompatH l) (hMain : B.Main l) (hC : B.Compat l) (h1 : B.FirstChernCompatible l)
    (e : E.EtFam l K) (he : e.Good) (hone : ∀ (M : Model l K) n, e M n 0 (GlobalTheory.EtC.one (l ^ n) _) = CH.oneH _)
    (hc1 : ∀ (M : Model l K) D v, HT.IsEtaleFirstChernUntwisted ζ D v → E.IsFirstChernClassOfLineBundle M.p (okToOC l K) D (e.tMul M v))
    (F : FMap Model.Sm r.perC r.iso (dat Amp) (datPull Amp)) (hF : FPlus (r.xmid ζ μ Amp) F) :
    XLaws (r.xmid ζ μ Amp) (GlueE.emap Amp e he) (GlueB'.bmap Amp hMain hC h1) (GlueB'.bphi Amp hMain hC h1) F := by sorry

alias «CrystallineSemistableComparison».«GlueP'».«xlaws» := P2M_CrystallineSemistableComparison_GlueP__xlaws_661d6c0640f9
