-- Prove2me | solution 1 for classify_intervals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:27:18.962267+00:00
-- url     : https://prove2.me/submissions/815e4cba-8cae-4501-99a9-6e248699a8cb

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_ce.hex_b8.Thm_not_ici
import Theorems.hex_cb.hex_61.Thm_not_iic
import Theorems.hex_0b.hex_87.Thm_not_ioc
import Theorems.hex_25.hex_ca.Thm_not_ico
import Theorems.hex_55.hex_b2.Thm_not_icc

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (U : Set Real) (hu : IsOpen U) (hc : IsPreconnected U) :
  (∃ x y, (Set.Ioo x y = U)) ∨
  (∃ (x : Real), (U = Set.Iio x)) ∨
  (∃ (x : Real), (Set.Ioi x = U)) ∨
  (U = univ) ∨ (U = ∅) := by
  have h : U ∈ (range (uncurry Icc)) ∪ range (uncurry Ico) ∪ range (uncurry Ioc) ∪ range (uncurry Ioo) ∪  (range Ici ∪ range Ioi ∪ range Iic ∪ range Iio ∪ {univ, ∅})
  rw [←setOfPred_isPreconnected_eq_of_ordered]
  simp
  exact hc
  simp only [union_insert, union_singleton, mem_insert_iff, mem_union, mem_range, Prod.exists,
    uncurry_apply_pair] at h
  cases h
  case inl h => tauto
  case inr h =>
    cases h
    case inl h => tauto
    case inr h =>
      cases h
      case inr h =>
        cases h
        case inl h =>
          cases h
          case inr h => by_contra
                        rcases h with ⟨ x', hx ⟩
                        apply not_iic
                        exact hu
                        exact hx
          case inl h =>
            cases h
            case inr h => right ; right ; left ; assumption
            case inl h => by_contra
                          rcases h with ⟨ x', hx ⟩
                          apply not_ici
                          exact hu
                          exact hx
        case inr h => tauto
      case inl h =>
        cases h
        case inr h => left ; tauto
        case inl h =>
          cases h
          case inl h =>
            cases h
            case inl h => rcases h with ⟨ x, y, hx ⟩
                          right ; right ; right ; right
                          apply not_icc
                          exact hu
                          exact hx
            case inr h => rcases h with ⟨ x, y, hx ⟩
                          right ; right ; right ; right
                          apply not_ico
                          exact hu
                          exact hx
          case inr h => rcases h with ⟨ x, y, hx ⟩
                        right
                        right
                        right
                        right
                        apply not_ioc
                        exact hu
                        exact hx
