-- Prove2me | Theorems.hex_0b.hex_62.Thm_GlobalTheory_HeckeCommFrame_commAt_of
-- name    : GlobalTheory.HeckeCommFrame.commAt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T17:39:59.822316+00:00
-- url     : https://prove2.me/theorems/0b624a2e-fd71-5eec-b85d-956eb0dffe0d
-- title:
--   Hecke Comm Frame: comm At of
-- statement:
--   The Hecke Comm Frame construction uses the comm At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutationAtSmallPlace.lean#L48-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutationAtSmallPlace.lean#L48-L69

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_7c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalElementsCommuteDistinctFinitePlacesStatement
import Definitions.hex_ac.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalAtPlaceConjProductStatement
import Definitions.hex_55.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelElementLocalCoprimeActsTriviallyStatement
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCosetProductsCommuteSplitPlaceStatement
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutationAtSmallPlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeCommFrame

theorem GlobalTheory.HeckeCommFrame.commAt_of {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D}
    {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz)
    (j : Fin D.R.m) (P : Formalism.CohomologicalDescent.LogSmallConstantBounds.Par) (w : HeightOneSpectrum (𝓞 D.what₂.LL)) : CommAt p j P w := by sorry
