-- Prove2me | solution 1 for Scott1980.Neighborhood.curryComb_isComputable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:03:35.840763+00:00
-- url     : https://prove2.me/submissions/cf01c1cc-a207-4073-af02-266598372936

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
import Theorems.hex_e2.hex_79.Thm_Scott1980_Neighborhood_curryComb_rel_recDecidable
import Theorems.hex_44.hex_36.Thm_Domain_Recursive_RecDecidable_re
import Theorems.hex_73.hex_d8.Thm_P2M_Domain_Recursive_RecDecidable__re_27223779b715
import Theorems.hex_4c.hex_91.Thm_Scott1980_Neighborhood_ComputablePresentation_eq_computable
import Theorems.hex_b1.hex_0f.Thm_Scott1980_Neighborhood_ComputablePresentation_incl_computable
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_a6.hex_23.Thm_Scott1980_Neighborhood_funConsChar_spec
import Theorems.hex_e2.hex_ea.Thm_Scott1980_Neighborhood_primrec_funConsChar


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution
    (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
    (P₂ : ComputablePresentation V₂) :
    ∃ (PA : ComputablePresentation (funSpace (prod V₀ V₁) V₂))
      (PB : ComputablePresentation (funSpace V₀ (funSpace V₁ V₂))),
      RecDecidable₂ (fun n m => (curryC V₀ V₁ V₂).rel (PA.X n) (PB.X m)) ∧
        IsComputableMap PA PB (curryC V₀ V₁ V₂) := by
  obtain ⟨incl0, hincl0p, hincl0s⟩ := P₀.incl_computable
  obtain ⟨fc0, hfc0p, hfc0s⟩ := P₀.cons_computable
  obtain ⟨incl1, hincl1p, hincl1s⟩ := P₁.incl_computable
  obtain ⟨fc1, hfc1p, hfc1s⟩ := P₁.cons_computable
  obtain ⟨incl2, hincl2p, hincl2s⟩ := P₂.incl_computable
  obtain ⟨eq2, heq2p, heq2s⟩ := P₂.eq_computable
  obtain ⟨fc2, hfc2p, hfc2s⟩ := P₂.cons_computable
  obtain ⟨inclpr, hinclprp, hinclprs⟩ := (prodPresentation P₀ P₁).incl_computable
  obtain ⟨fcpr, hfcprp, hfcprs⟩ := (prodPresentation P₀ P₁).cons_computable
  -- inner function space `Pc = (𝒟₁ → 𝒟₂)`
  let Pc : ComputablePresentation (funSpace V₁ V₂) :=
    funPresentation P₁ P₂ (funConsChar P₁ P₂ fc1 fc2) incl1 incl2 eq2
      (funConsChar_spec P₁ P₂ fc1 fc2 (fun s => (hfc1s s).symm) (fun s => (hfc2s s).symm))
      (primrec_funConsChar P₁ P₂ fc1 fc2 hfc1p hfc2p)
      (fun s => (hincl1s s).symm) hincl1p (fun s => (hincl2s s).symm) hincl2p
      (fun s => (heq2s s).symm) heq2p
  obtain ⟨inclc, hinclcp, hinclcs⟩ := Pc.incl_computable
  obtain ⟨eqc, heqcp, heqcs⟩ := Pc.eq_computable
  obtain ⟨fcc, hfccp, hfccs⟩ := Pc.cons_computable
  -- domain function space `PA = (𝒟₀×𝒟₁ → 𝒟₂)`
  let PA : ComputablePresentation (funSpace (prod V₀ V₁) V₂) :=
    funPresentation (prodPresentation P₀ P₁) P₂
      (funConsChar (prodPresentation P₀ P₁) P₂ fcpr fc2) inclpr incl2 eq2
      (funConsChar_spec (prodPresentation P₀ P₁) P₂ fcpr fc2
        (fun s => (hfcprs s).symm) (fun s => (hfc2s s).symm))
      (primrec_funConsChar (prodPresentation P₀ P₁) P₂ fcpr fc2 hfcprp hfc2p)
      (fun s => (hinclprs s).symm) hinclprp (fun s => (hincl2s s).symm) hincl2p
      (fun s => (heq2s s).symm) heq2p
  -- codomain function space `PB = (𝒟₀ → (𝒟₁ → 𝒟₂))`
  let PB : ComputablePresentation (funSpace V₀ (funSpace V₁ V₂)) :=
    funPresentation P₀ Pc (funConsChar P₀ Pc fc0 fcc) incl0 inclc eqc
      (funConsChar_spec P₀ Pc fc0 fcc (fun s => (hfc0s s).symm) (fun s => (hfccs s).symm))
      (primrec_funConsChar P₀ Pc fc0 fcc hfc0p hfccp)
      (fun s => (hincl0s s).symm) hincl0p (fun s => (hinclcs s).symm) hinclcp
      (fun s => (heqcs s).symm) heqcp
  have hRec : RecDecidable₂ (fun n m => (curryC V₀ V₁ V₂).rel (PA.X n) (PB.X m)) :=
    curryComb_rel_recDecidable P₀ P₁ P₂
      (funConsChar (prodPresentation P₀ P₁) P₂ fcpr fc2) (funConsChar P₀ Pc fc0 fcc)
      (funConsChar P₁ P₂ fc1 fc2) PA PB Pc rfl rfl rfl
      (funConsChar_spec (prodPresentation P₀ P₁) P₂ fcpr fc2
        (fun s => (hfcprs s).symm) (fun s => (hfc2s s).symm))
      (funConsChar_spec P₁ P₂ fc1 fc2 (fun s => (hfc1s s).symm) (fun s => (hfc2s s).symm))
      (primrec_funConsChar P₀ Pc fc0 fcc hfc0p hfccp)
      (primrec_funConsChar P₁ P₂ fc1 fc2 hfc1p hfc2p)
  exact ⟨PA, PB, hRec, hRec.re⟩
end Scott1980.Neighborhood
