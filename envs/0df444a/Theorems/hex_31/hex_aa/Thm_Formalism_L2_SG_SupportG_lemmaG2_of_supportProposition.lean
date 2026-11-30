-- Prove2me | Theorems.hex_31.hex_aa.Thm_Formalism_L2_SG_SupportG_lemmaG2_of_supportProposition
-- name    : Formalism.L2.SG.SupportG.lemmaG2_of_supportProposition
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:45:16.688442+00:00
-- url     : https://prove2.me/theorems/31aa5865-be99-5c57-a6d7-5e30af333972
-- title:
--   Support G: lemma G2 of support Proposition
-- statement:
--   The Support G construction uses the lemma G2 of support Proposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L210-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L210-L219

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SupportG
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.SupportG.lemmaG2_of_supportProposition {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    {Y : TermTie D} {X : ∀ u u' : D.what₂.Word, TermLoc D Y δ M u u'} {cN : D.what₂.Word → D.what₂.Word → ℝ}
    (hA : ∀ p, Agree δ M p) (H : SupportUnderDensityBound δ M X cN)
    (hC : ∀ u u' : D.what₂.Word, (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] →
      Formalism.MainNotions.LocalBesselAndTopKernel.GLOB.CNT (X u u') (cN u u') ∧ PartnerSum (X u u'))
    (hfin : ∀ (T T' : ℕ) (w w' : Point D.host.E (D.R.rS + 1)),
      (Function.mulSupport fun p => KtopP M δ T T' p w w').Finite) :
    Formalism.MainNotions.LocalBesselAndTopKernel.GLOB.G2 δ M X cN := by sorry
