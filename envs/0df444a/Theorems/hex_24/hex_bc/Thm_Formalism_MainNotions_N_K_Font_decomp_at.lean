-- Prove2me | Theorems.hex_24.hex_bc.Thm_Formalism_MainNotions_N_K_Font_decomp_at
-- name    : Formalism.MainNotions.N.K.Font.decomp_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:31.108356+00:00
-- url     : https://prove2.me/theorems/24bc5f29-08d7-5d8f-b667-272450a308f6
-- title:
--   Font: decomp at
-- statement:
--   The Font construction uses the decomp at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L200-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L200-L243

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)

theorem Formalism.MainNotions.N.K.Font.decomp_at (hDec : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    ∃ e' : (Fin D.R.nV → Br.LL D.nbr i w hw) ≃ₗ[Br.LL D.nbr i w hw]
        (Fin D.R.r → Br.LL D.nbr i w hw) × (Fin D.R.t → Fin 1 → Br.LL D.nbr i w hw),
      ∀ g v, e' (matRep (Kf := Br.LL D.nbr i w hw) (TBa.MsW i r hw π) g v) =
        (matRep (Br.loc D.nbr i w hw (WpO D.nd i ρ π)) g (e' v).1, TBa.sumRep (MsC i hw) id g (e' v).2) := by sorry
